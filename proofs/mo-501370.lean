import OMAStatements.S_mo_501370
import Mathlib

namespace OMA_H_O
open scoped ModularForm MatrixGroups ArithmeticFunction.sigma
open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries PowerSeries

noncomputable def mp : ℤ⟦X⟧ →+* ℂ⟦X⟧ := map (Int.castRingHom ℂ)

lemma mp_coeff (P : ℤ⟦X⟧) n : (mp P).coeff n = (P.coeff n : ℂ) := by simp [mp]

def B (k : ℤ) (P : ℤ⟦X⟧) : Prop := ∃ b : ModularForm 𝒮ℒ k, qExpansion 1 b = mp P

lemma B.mul {k l j P Q} (e : k + l = j) : B k P → B l Q → B j (P * Q)
  | ⟨f, hf⟩, ⟨g, hg⟩ => e ▸ ⟨f.mul g, by rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, hf, hg, map_mul]⟩

lemma B.pow {k P} (n : ℕ) : B k P → B (n * k) (P ^ n)
  | ⟨f, hf⟩ => ⟨f.pow n, by rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, hf, map_pow]⟩

lemma Bz {m : ℤ} {k P} (h : B k P) (h0 : ∀ f : ModularForm 𝒮ℒ k, f = 0) (n : ℕ) : m ∣ P.coeff n := by
  obtain ⟨f, hf⟩ := h
  simp [map_injective (Int.castRingHom ℂ) Int.cast_injective
    (by rw [map_zero, ← hf, h0 f]; exact qExpansion_zero 1 : mp P = mp 0)]

lemma dm {m : ℤ} {N : ℕ} (A : ℤ⟦X⟧) {T : ℤ⟦X⟧} (h : ∀ n ≤ N, m ∣ T.coeff n) :
    ∀ n ≤ N, m ∣ (A * T).coeff n := fun n hn => by
  rw [coeff_mul]; exact Finset.dvd_sum fun p hp => (h _ (by simp at hp; omega)).mul_left _

noncomputable def sA : ℤ⟦X⟧ := PowerSeries.mk fun n => (σ 3 n : ℤ)
noncomputable def sB : ℤ⟦X⟧ := PowerSeries.mk fun n => (σ 5 n : ℤ)

lemma qE4 : qExpansion 1 E₄ = mp (1 + 240 * sA) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩, mp_coeff, show (240 : ℤ⟦X⟧) = C 240 from rfl, map_add, coeff_C_mul,
    show bernoulli 4 = -1 / 30 by decide +kernel]
  split_ifs <;> norm_num [*, sA]

lemma qE6 : qExpansion 1 E₆ = mp (1 - 504 * sB) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩, mp_coeff, show (504 : ℤ⟦X⟧) = C 504 from rfl, map_sub, coeff_C_mul,
    show bernoulli 6 = 1 / 42 by decide +kernel]
  split_ifs <;> norm_num [*, sB]

lemma exS : ∃ D, (1 + 240 * sA) ^ 3 - (1 - 504 * sB) ^ 2 = 1728 * D := by
  choose s hs using fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * σ 3 n + 7 * σ 5 n) 12).1 (by
    push_cast [ArithmeticFunction.sigma_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun d _ => by generalize (d : ZMod 12) = x; revert x; decide)
  have hS : 5 * sA + 7 * sB = 12 * PowerSeries.mk s := by
    show C 5 * sA + C 7 * sB = C 12 * PowerSeries.mk s
    ext n; simpa [sA, sB, -eq_intCast] using hs n
  exact ⟨PowerSeries.mk s + 100 * sA ^ 2 + 8000 * sA ^ 3 - 147 * sB ^ 2, by linear_combination 144 * hS⟩

lemma exU : ∃ U, constantCoeff U = 1 ∧ qExpansion 1 discriminant = mp (X * U) := by
  obtain ⟨D, hD⟩ := exS
  have : qExpansion 1 discriminant = mp D := (smul_right_inj (by norm_num : (1728 : ℂ) ≠ 0)).1 (by
    rw [← CuspForm.coe_discriminant, ← ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      show (1728 : ℂ) • ⇑CuspForm.discriminant = ⇑(E₄.pow 3) - ⇑(E₆.pow 2) by
        ext z; simp only [Pi.smul_apply, smul_eq_mul, CuspForm.coe_discriminant,
          discriminant_eq_E₄_cube_sub_E₆_sq, Pi.sub_apply, ModularForm.coe_pow, Pi.pow_apply]; ring,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, qE4, qE6, ← map_pow, ← map_pow,
      ← map_sub, hD, map_mul, map_ofNat, smul_eq_C_mul, map_ofNat])
  have h0 := CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant, this, mp_coeff] at h0
  obtain ⟨U, rfl⟩ := X_dvd_iff.2 (show constantCoeff D = 0 by simpa using h0)
  have h1 := discriminant_qExpansion_coeff_one
  rw [this, mp_coeff, show 1 = 0 + 1 from rfl, coeff_succ_X_mul] at h1
  exact ⟨U, by simpa using h1, this⟩

lemma exG (k : ℕ) (hk : Even k) (h2 : k ≠ 2) : ∃ P, constantCoeff P = 1 ∧ B k P :=
  ⟨_, by simp [sA, sB], (B.pow (k / 4 - k % 4 / 2) ⟨E₄, qE4⟩).mul (by grind) (B.pow (k % 4 / 2) ⟨E₆, qE6⟩)⟩

lemma key (m : ℤ) (k : ℕ) (P : ℤ⟦X⟧) (hB : B k P) (h : ∀ n ≤ k / 12, m ∣ P.coeff n) :
    ∀ n, m ∣ P.coeff n := by
  induction k using Nat.strong_induction_on generalizing P with | _ k ih =>
  rcases Nat.even_or_odd k with hk | hk
  swap; exact Bz hB (levelOne_odd_weight_eq_zero (by exact_mod_cast hk))
  by_cases h2 : k = 2
  · subst h2; exact Bz hB (rank_zero_iff_forall_zero.1 levelOne_weight_two_rank_zero)
  obtain ⟨G, hG, g, hg⟩ := exG k hk h2
  obtain ⟨f, hf⟩ := hB
  obtain ⟨U, hU1, hU⟩ := exU
  obtain ⟨V, hV⟩ : ∃ V, U * V = 1 := ⟨_, mul_invOfUnit U 1 (by simpa using hU1)⟩
  obtain ⟨T, hT⟩ := X_dvd_iff.2 (show constantCoeff (P - P.coeff 0 • G) = 0 by simp [hG])
  obtain ⟨F, e⟩ : B k (X * T) := ⟨f - (P.coeff 0 : ℂ) • g, by
    rw [← hT, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, hf, hg, map_sub, map_zsmul,
      Int.cast_smul_eq_zsmul]⟩
  have e0 : (qExpansion 1 F).coeff 0 = 0 := by simp [e, mp]
  have hS : B (k - 12) (V * T) := ⟨_, mul_left_cancel₀
    (fun h => by simpa [h] using discriminant_qExpansion_coeff_one)
    ((qExpansion_eq_qExpansion_discriminant_mul F e0).symm.trans
      (e.trans (by rw [hU, ← map_mul]; congr 1; linear_combination (-X * T) * hV)))⟩
  have hX : ∀ n ≤ k / 12, m ∣ (X * T).coeff n := fun n hn => by
    rw [← hT]; simpa [-zsmul_eq_mul] using dvd_sub (h n hn) ((h 0 (by omega)).mul_right (G.coeff n))
  have hVT : ∀ n, m ∣ (V * T).coeff n := by
    rcases lt_or_ge k 12 with h12 | h12
    · exact Bz hS (rank_zero_iff_forall_zero.1 (levelOne_neg_weight_rank_zero (by omega)))
    · exact ih (k - 12) (by omega) _ (by rwa [Nat.cast_sub h12])
        (dm V fun n hn => by simpa using hX (n + 1) (by omega))
  intro n
  have := dm (X * U) (fun j _ => hVT j) n le_rfl
  rw [show X * U * (V * T) = P - P.coeff 0 • G by rw [hT]; linear_combination X * T * hV] at this
  simpa [-zsmul_eq_mul] using dvd_add this ((h 0 (by omega)).mul_right (G.coeff n))

end OMA_H_O

open OMA_H_O ModularForm PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_501370.main := by
  refine ⟨fun k f h => sturm_bound_levelOne_nat ((Nat.cast_lt.2 (k / 12).lt_succ_self).trans_le
    (nat_le_order _ _ fun i hi => h i (by omega))), fun k hk h2 i hi h3 => ?_, fun k m f hf h => ?_⟩
  · obtain ⟨G, hG, hB⟩ := exG _ (by grind) h3
    obtain ⟨U, hU1, hU⟩ := exU
    obtain ⟨b, hb⟩ : B k _ := (B.pow i (⟨CuspForm.discriminant, hU⟩ : B 12 _)).mul (by omega) hB
    refine ⟨b, fun n => ⟨_, by rw [hb, mp_coeff]⟩, fun j hj => ?_, ?_⟩ <;>
      rw [hb, mp_coeff, mul_pow, mul_assoc, coeff_X_pow_mul']
    · simp [not_le.2 hj]
    · simp [hG, hU1]
  · choose z hz using hf
    have := key m k (mk z) ⟨f, by ext; simp [mp_coeff, hz]⟩ fun n hn => by
      obtain ⟨w, hw, hd⟩ := h n hn; rw [hz] at hw; simpa [Int.cast_injective hw] using hd
    exact fun n => ⟨z n, hz n, by simpa using this n⟩
