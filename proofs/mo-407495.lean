import OMAStatements.S_mo_407495
import Mathlib

open OMA.S_mo_407495

theorem OMA.solution : type_of% @OMA.S_mo_407495.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n M N P
    refine ⟨Matrix.det_one, fun hM hN => by rw [Matrix.det_mul, hM, hN, mul_one], fun hM => ?_⟩
    rw [Matrix.det_mul, Matrix.det_mul, hM, mul_one, ← Matrix.det_mul]
    have h1 : P.1 * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1 = 1 := Units.mul_inv P
    rw [h1, Matrix.det_one]
  · intro n r ζ a hprim hdet
    rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum] at hdet
    exact hprim.dvd_of_pow_eq_one _ hdet
  · intro r k ζ hr hk hkr hprim
    constructor
    · rw [Matrix.det_diagonal, Fin.prod_univ_two]
      change ζ ^ k * ζ ^ (r - k) = 1
      rw [← pow_add, show k + (r - k) = r by omega]
      exact hprim.pow_eq_one
    · rw [show k + (r - k) = r by omega, Nat.div_self (by omega)]
  · rw [Matrix.det_diagonal, Fin.prod_univ_two]
    change Complex.I * Complex.I ≠ 1
    rw [Complex.I_mul_I]
    norm_num
  · intro G X _ _ _ p hfix hfree
    refine ⟨eq_top_iff.mpr fun g _ => hfix g, fun x hx => ?_⟩
    have hbot : MulAction.stabilizer G x = ⊥ :=
      eq_bot_iff.mpr fun g hg => hfree x hx g hg
    refine ⟨hbot, ?_⟩
    have hbij : Function.Bijective (fun g : G => (⟨g • x, ⟨g, rfl⟩⟩ : MulAction.orbit G x)) := by
      refine ⟨fun g1 g2 heq => ?_, fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
      have h1 : g1 • x = g2 • x := congrArg Subtype.val heq
      have h2 : (g2⁻¹ * g1) • x = x := by rw [mul_smul, h1, inv_smul_smul]
      exact eq_of_inv_mul_eq_one (hfree x hx _ h2) |>.symm
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card]
