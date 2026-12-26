import OMAStatements.S_mo_284082
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_284082

lemma norm_inc (k : Type*) [Field k] (r : ℕ) (hr : (r : k) ≠ 0) (c : k) :
    normTrace k r (scalarInc k r c) = c := by
  simp only [normTrace, scalarInc, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp

lemma mem_sl (k : Type*) [Field k] (r : ℕ) (A : Matrix (Fin r) (Fin r) k) :
    A ∈ slSub k r ↔ Matrix.trace A = 0 := by
  simp [slSub, LinearMap.mem_ker]

lemma trace_inc (k : Type*) [Field k] (r : ℕ) (c : k) :
    Matrix.trace (scalarInc k r c) = c * r := by
  simp [scalarInc, Matrix.trace_smul, Matrix.trace_one]

end OMA_Helpers

open OMA.S_mo_284082 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_284082.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ r hr
    refine ⟨LinearMap.ext fun c => norm_inc k r hr c,
      Function.LeftInverse.injective (norm_inc k r hr),
      Function.RightInverse.surjective (norm_inc k r hr), ?_, ?_⟩
    · intro A
      refine ⟨normTrace k r A, A - scalarInc k r (normTrace k r A), ?_, by abel⟩
      rw [mem_sl, Matrix.trace_sub, trace_inc]
      simp only [normTrace, LinearMap.coe_mk, AddHom.coe_mk]
      field_simp
      ring
    · rw [eq_bot_iff]
      rintro A ⟨⟨c, rfl⟩, h⟩
      have h' := (mem_sl k r _).1 h
      rw [trace_inc] at h'
      have hc : c = 0 := (mul_eq_zero.1 h').resolve_right hr
      simp [hc]
  · intro k _ H M _ _ _ _ ι ρ h hM
    have hH : Subsingleton H :=
      (Function.LeftInverse.injective (g := ρ) (f := ι)
        (fun x => LinearMap.congr_fun h x)).subsingleton
    exact ⟨hH, Module.finrank_zero_of_subsingleton⟩
  · intro k _ q pg hq hp
    subst hq hp
    simp
  · intro D _ deg K h m hm
    rw [map_neg] at h
    have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    constructor
    · nlinarith
    · push_cast
      linarith
  · intro R _ _ deg hmul s hs hs0 hu m hm t ht
    have hpow : ∀ n : ℕ, s ^ (n + 1) ∈ deg ((n + 1 : ℕ) : ℤ) := by
      intro n
      induction n with
      | zero => simpa using hs
      | succ n ih =>
        have := hmul _ _ _ ih _ hs
        rw [pow_succ]
        exact_mod_cast this
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h0 := hmul _ _ _ ht _ (hpow n)
    rw [neg_add_cancel] at h0
    have h1 := hu _ h0 (Dvd.dvd.mul_left (dvd_pow_self s (Nat.succ_ne_zero n)) t)
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hs0)
