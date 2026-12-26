import OMAStatements.S_mo_367990
import Mathlib

open OMA.S_mo_367990

namespace OMAMo367990Proof

/-! ### 1. Group order, center, unipotent class, and traces for `SL_2(K)` in characteristic 2 -/

private lemma card_sl2_field {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    Nat.card (SL2 K) = Fintype.card K * (Fintype.card K ^ 2 - 1) := by
  rw [Nat.card_eq_fintype_card]
  have hcard_nonzero : (Finset.univ.filter fun v : K × K => v ≠ (0, 0)).card =
      Fintype.card K ^ 2 - 1 := by
    have hf : (Finset.univ.filter fun v : K × K => v ≠ (0, 0)) = Finset.univ \ {(0, 0)} := by
      ext v; simp
    rw [hf, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod, Finset.card_singleton, sq]
  have hfiber : ∀ v : K × K, v ≠ (0, 0) →
      (Finset.univ.filter fun g : SL2 K => (g.val 0 0, g.val 0 1) = v).card = Fintype.card K := by
    intro ⟨a, b⟩ hne
    by_cases ha : a ≠ 0
    · refine Finset.card_bij (fun g _ => g.val 1 0) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro g₁ hg₁ g₂ hg₂ h10
        have h1 := (Finset.mem_filter.mp hg₁).2
        have h2 := (Finset.mem_filter.mp hg₂).2
        have h00₁ : g₁.val 0 0 = a := congr_arg Prod.fst h1
        have h01₁ : g₁.val 0 1 = b := congr_arg Prod.snd h1
        have h00₂ : g₂.val 0 0 = a := congr_arg Prod.fst h2
        have h01₂ : g₂.val 0 1 = b := congr_arg Prod.snd h2
        have hd₁ := Matrix.det_fin_two g₁.val; rw [g₁.prop] at hd₁
        have hd₂ := Matrix.det_fin_two g₂.val; rw [g₂.prop] at hd₂
        have h11 : g₁.val 1 1 = g₂.val 1 1 := by
          rw [h00₁, h01₁] at hd₁; rw [h00₂, h01₂, ← h10] at hd₂
          exact mul_left_cancel₀ ha (by linear_combination hd₂ - hd₁)
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h00₁, h01₁, h00₂, h01₂, h10, h11]
      · intro c _
        let d : K := (1 + b * c) / a
        have hdet : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
          rw [Matrix.det_fin_two]; simp [d]; field_simp [ha]; ring
        exact ⟨⟨!![a, b; c, d], hdet⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · push Not at ha
      have hb : b ≠ 0 := fun h0 => hne (Prod.ext ha h0)
      refine Finset.card_bij (fun g _ => g.val 1 1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro g₁ hg₁ g₂ hg₂ h11
        have h1 := (Finset.mem_filter.mp hg₁).2
        have h2 := (Finset.mem_filter.mp hg₂).2
        have h00₁ : g₁.val 0 0 = a := congr_arg Prod.fst h1
        have h01₁ : g₁.val 0 1 = b := congr_arg Prod.snd h1
        have h00₂ : g₂.val 0 0 = a := congr_arg Prod.fst h2
        have h01₂ : g₂.val 0 1 = b := congr_arg Prod.snd h2
        have hd₁ := Matrix.det_fin_two g₁.val; rw [g₁.prop] at hd₁
        have hd₂ := Matrix.det_fin_two g₂.val; rw [g₂.prop] at hd₂
        have h10 : g₁.val 1 0 = g₂.val 1 0 := by
          rw [h00₁, h01₁, ha] at hd₁; rw [h00₂, h01₂, ha] at hd₂
          exact mul_left_cancel₀ hb (by linear_combination hd₁ - hd₂)
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h00₁, h01₁, h00₂, h01₂, h10, h11]
      · intro d _
        let c : K := -b⁻¹
        have hdet : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
          rw [Matrix.det_fin_two]; simp [ha, c]; field_simp [hb]
        exact ⟨⟨!![a, b; c, d], hdet⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (SL2 K)))
    (t := Finset.univ.filter fun v : K × K => v ≠ (0, 0))
    (f := fun g => (g.val 0 0, g.val 0 1))
    (fun g _ => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h0
      have hd := Matrix.det_fin_two g.val; rw [g.prop] at hd
      have h00 : g.val 0 0 = 0 := congr_arg Prod.fst h0
      have h01 : g.val 0 1 = 0 := congr_arg Prod.snd h0
      rw [h00, h01] at hd; simp at hd)
  rw [Finset.card_univ] at hpart
  rw [hpart, Finset.sum_congr rfl fun v hv => hfiber v (Finset.mem_filter.mp hv).2,
    Finset.sum_const, smul_eq_mul, hcard_nonzero, mul_comm]

private lemma sl2_char2_props {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] :
    let q := Fintype.card K
    Nat.card (SL2 K) = q * (q ^ 2 - 1) ∧
    Subgroup.center (SL2 K) = ⊥ ∧
    (Finset.univ.filter (fun g : SL2 K => g ≠ 1 ∧ Matrix.trace g.val = 0)).card = q ^ 2 - 1 ∧
    (∀ g : SL2 K, g ≠ 1 → Matrix.trace g.val = 0 →
      (g.val - 1) ^ 2 = 0 ∧ ∃ h : SL2 K, h * g * h⁻¹ = ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩) ∧
    (Finset.univ.filter (fun t : K => t ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧ a + a⁻¹ = t)).card = (q - 2) / 2 ∧
    (Finset.univ.filter (fun t : K => t ≠ 0 ∧ ∀ a : K, a ^ 2 + t * a + 1 ≠ 0)).card = q / 2 := by
  intro q
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg : ∀ x : K, -x = x := fun x => eq_of_sub_eq_zero (by linear_combination -x * h2)
  have hadd_self : ∀ x : K, x + x = 0 := fun x => by linear_combination x * h2
  have hsq_add : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    linear_combination x * y * h2
  have hinv_eq : ∀ a : K, a ≠ 0 → a + a⁻¹ = 0 → a = 1 := fun a ha h0 => by
    have ha2 : a ^ 2 = 1 := by
      have : a * (a + a⁻¹) = 0 := by rw [h0, mul_zero]
      rw [mul_add, mul_inv_cancel₀ ha] at this
      rw [sq, ← hneg 1]; exact eq_neg_of_add_eq_zero_left this
    have hfac : (a + 1) ^ 2 = 0 := by rw [hsq_add, ha2, one_pow, hadd_self]
    have : a + 1 = 0 := eq_zero_of_pow_eq_zero hfac
    rw [← hneg 1]; exact eq_neg_of_add_eq_zero_left this
  have hcent : Subgroup.center (SL2 K) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    let u1 : SL2 K := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    let u2 : SL2 K := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
    have hc1 := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hg) u1)
    have hc2 := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hg) u2)
    have h10 : g.val 1 0 = 0 := by
      have := congr_fun (congr_fun hc1 0) 0
      change (u1.val * g.val) 0 0 = (g.val * u1.val) 0 0 at this
      simp [u1, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
    have hdiag : g.val 0 0 = g.val 1 1 := by
      have := congr_fun (congr_fun hc1 0) 1
      change (u1.val * g.val) 0 1 = (g.val * u1.val) 0 1 at this
      simp [u1, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact add_left_cancel (show g.val 0 1 + g.val 0 0 = g.val 0 1 + g.val 1 1 by
        rw [add_comm (g.val 0 1) (g.val 0 0)]; exact this.symm)
    have h01 : g.val 0 1 = 0 := by
      have := congr_fun (congr_fun hc2 0) 0
      change (u2.val * g.val) 0 0 = (g.val * u2.val) 0 0 at this
      simp [u2, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
    have hd := Matrix.det_fin_two g.val; rw [g.prop, h10, h01, hdiag] at hd
    have hsq1 : (g.val 0 0) ^ 2 = 1 := by rw [sq, hdiag]; simpa using hd.symm
    have h00 : g.val 0 0 = 1 := by
      have : (g.val 0 0 + 1) ^ 2 = 0 := by rw [hsq_add, hsq1, one_pow, hadd_self]
      have h0 := eq_zero_of_pow_eq_zero this
      have h1 : g.val 0 0 = -1 := eq_neg_of_add_eq_zero_left h0
      rw [h1, hneg]
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10]
    exact hdiag.symm.trans h00
  have htr_unip : ∀ g : SL2 K, Matrix.trace g.val = 0 → g.val 1 1 = g.val 0 0 := fun g htr => by
    have : g.val 0 0 + g.val 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    rw [← hneg (g.val 0 0)]; exact eq_neg_of_add_eq_zero_right this
  have hunip_card : (Finset.univ.filter (fun g : SL2 K => g ≠ 1 ∧ Matrix.trace g.val = 0)).card =
      q ^ 2 - 1 := by
    have hsq_inj : Function.Injective (fun x : K => x ^ 2) := fun x y hxy => by
      dsimp only at hxy
      have : (x + y) ^ 2 = 0 := by rw [hsq_add, hxy, hadd_self]
      have h0 := eq_zero_of_pow_eq_zero this; rw [← hneg y]; exact eq_neg_of_add_eq_zero_left h0
    have hsq_surj : Function.Surjective (fun x : K => x ^ 2) :=
      Finite.injective_iff_surjective.mp hsq_inj
    have hbij : (Finset.univ.filter (fun g : SL2 K => g ≠ 1 ∧ Matrix.trace g.val = 0)).card =
        (Finset.univ.filter (fun p : K × K => p ≠ (0, 0))).card := by
      refine Finset.card_bij (fun g _ => (g.val 0 1, g.val 1 0)) ?_ ?_ ?_
      · intro g hg
        rcases (Finset.mem_filter.mp hg).2 with ⟨hne, htr⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hne ?_⟩
        have h01 : g.val 0 1 = 0 := congr_arg Prod.fst h0
        have h10 : g.val 1 0 = 0 := congr_arg Prod.snd h0
        have h11 := htr_unip g htr
        have hd := Matrix.det_fin_two g.val; rw [g.prop, h01, h10, h11] at hd
        have h00 : g.val 0 0 = 1 := hsq_inj (by dsimp only; rw [sq, one_pow]; simpa using hd.symm)
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11.trans h00, h01, h10]
      · intro g₁ hg₁ g₂ hg₂ heq
        have htr₁ := (Finset.mem_filter.mp hg₁).2.2
        have htr₂ := (Finset.mem_filter.mp hg₂).2.2
        have h01 : g₁.val 0 1 = g₂.val 0 1 := congr_arg Prod.fst heq
        have h10 : g₁.val 1 0 = g₂.val 1 0 := congr_arg Prod.snd heq
        have h11₁ := htr_unip g₁ htr₁; have h11₂ := htr_unip g₂ htr₂
        have hd₁ := Matrix.det_fin_two g₁.val; rw [g₁.prop, h11₁] at hd₁
        have hd₂ := Matrix.det_fin_two g₂.val; rw [g₂.prop, h11₂] at hd₂
        have h00 : g₁.val 0 0 = g₂.val 0 0 := hsq_inj (by
          dsimp only; rw [sq, sq]; rw [h01, h10] at hd₁; linear_combination hd₂ - hd₁)
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [h00, h11₁.trans (h00.trans h11₂.symm), h01, h10]
      · intro ⟨b, c⟩ hne
        obtain ⟨a, ha⟩ := hsq_surj (1 + b * c)
        dsimp only at ha
        have hdet : (!![a, b; c, a] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
          rw [Matrix.det_fin_two]; simp; rw [← sq, ha, sub_eq_add_neg, hneg, add_assoc, hadd_self, add_zero]
        let g : SL2 K := ⟨!![a, b; c, a], hdet⟩
        refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · intro h1
          have hb0 : b = 0 := by simpa [g] using congr_fun (congr_fun (congr_arg Subtype.val h1) 0) 1
          have hc0 : c = 0 := by simpa [g] using congr_fun (congr_fun (congr_arg Subtype.val h1) 1) 0
          exact (Finset.mem_filter.mp hne).2 (Prod.ext hb0 hc0)
        · simp [g, Matrix.trace, Matrix.diag, Fin.sum_univ_two, hadd_self]
    rw [hbij]
    have hf : (Finset.univ.filter fun v : K × K => v ≠ (0, 0)) = Finset.univ \ {(0, 0)} := by
      ext v; simp
    rw [hf, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Finset.card_singleton, sq]
  have hunip_conj : ∀ g : SL2 K, g ≠ 1 → Matrix.trace g.val = 0 →
      (g.val - 1) ^ 2 = 0 ∧ ∃ h : SL2 K, h * g * h⁻¹ = ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩ := by
    intro g hne htr
    have h11 := htr_unip g htr
    have hd := Matrix.det_fin_two g.val; rw [g.prop, h11] at hd
    have hmul2 : ∀ x : K, x * 2 = 0 := fun x => by rw [h2, mul_zero]
    have hsq : (g.val - 1) ^ 2 = 0 := by
      ext i j; rw [sq]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
      · have : g.val 0 0 * g.val 0 0 - g.val 0 1 * g.val 1 0 = 1 := hd.symm
        calc (g.val 0 0 - 1) * (g.val 0 0 - 1) + g.val 0 1 * g.val 1 0
            = g.val 0 0 * g.val 0 0 + g.val 0 1 * g.val 1 0 + 1 - g.val 0 0 * 2 := by ring
          _ = (g.val 0 0 * g.val 0 0 - g.val 0 1 * g.val 1 0) + 1 := by
                rw [hmul2, sub_zero, sub_eq_add_neg, hneg]
          _ = 0 := by rw [this, hadd_self]
      · calc (g.val 0 0 - 1) * g.val 0 1 + g.val 0 1 * (g.val 0 0 - 1)
            = (g.val 0 0 - 1) * g.val 0 1 + (g.val 0 0 - 1) * g.val 0 1 := by ring
          _ = 0 := hadd_self _
      · calc g.val 1 0 * (g.val 0 0 - 1) + (g.val 0 0 - 1) * g.val 1 0
            = g.val 1 0 * (g.val 0 0 - 1) + g.val 1 0 * (g.val 0 0 - 1) := by ring
          _ = 0 := hadd_self _
      · have : g.val 0 0 * g.val 0 0 - g.val 0 1 * g.val 1 0 = 1 := hd.symm
        calc g.val 1 0 * g.val 0 1 + (g.val 0 0 - 1) * (g.val 0 0 - 1)
            = g.val 0 0 * g.val 0 0 + g.val 0 1 * g.val 1 0 + 1 - g.val 0 0 * 2 := by ring
          _ = (g.val 0 0 * g.val 0 0 - g.val 0 1 * g.val 1 0) + 1 := by
                rw [hmul2, sub_zero, sub_eq_add_neg, hneg]
          _ = 0 := by rw [this, hadd_self]
    refine ⟨hsq, ?_⟩
    have hsq_inj : Function.Injective (fun x : K => x ^ 2) := fun x y hxy => by
      dsimp only at hxy
      have : (x + y) ^ 2 = 0 := by rw [hsq_add, hxy, hadd_self]
      have h0 := eq_zero_of_pow_eq_zero this; rw [← hneg y]; exact eq_neg_of_add_eq_zero_left h0
    have hsq_surj : Function.Surjective (fun x : K => x ^ 2) :=
      Finite.injective_iff_surjective.mp hsq_inj
    let u0 : SL2 K := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    by_cases hc : g.val 1 0 ≠ 0
    · obtain ⟨α, hα⟩ := hsq_surj (g.val 1 0)
      dsimp only at hα
      have hα0 : α ≠ 0 := fun h0 => hc (by rw [← hα, h0, zero_pow two_ne_zero])
      let h : SL2 K := ⟨!![0, α⁻¹; α, α⁻¹ * (g.val 0 0 + 1)], by
        rw [Matrix.det_fin_two]; simp [hα0, hneg]⟩
      refine ⟨h, ?_⟩
      have hmul : h * g = u0 * h := by
        apply Subtype.ext; ext i j
        change (h.val * g.val) i j = (u0.val * h.val) i j
        fin_cases i <;> fin_cases j <;>
          simp [h, u0, Matrix.mul_apply, Fin.sum_univ_two, h11]
        · rw [← hα, sq]; field_simp [hα0]
        · rw [show α⁻¹ + α⁻¹ * (g.val 0 0 + 1) = α⁻¹ * g.val 0 0 + (α⁻¹ + α⁻¹) by ring,
            hadd_self, add_zero]
        · rw [← hα, sq]; field_simp [hα0]
          rw [← add_assoc, hadd_self, zero_add]
        · have : α * g.val 0 1 = α⁻¹ * (g.val 1 0 * g.val 0 1) := by
            rw [← hα, sq]; field_simp [hα0]
          have hd' : g.val 1 0 * g.val 0 1 = g.val 0 0 * g.val 0 0 + 1 := by
            have hsub : g.val 0 0 * g.val 0 0 - g.val 0 1 * g.val 1 0 = 1 := hd.symm
            rw [sub_eq_add_neg, hneg, mul_comm (g.val 0 1)] at hsub
            calc g.val 1 0 * g.val 0 1
                = (g.val 0 0 * g.val 0 0 + g.val 1 0 * g.val 0 1) + g.val 0 0 * g.val 0 0 := by
                    rw [add_comm (g.val 0 0 * g.val 0 0), add_assoc, hadd_self, add_zero]
              _ = 1 + g.val 0 0 * g.val 0 0 := by rw [hsub]
              _ = g.val 0 0 * g.val 0 0 + 1 := add_comm _ _
          rw [this, hd']
          calc α⁻¹ * (g.val 0 0 * g.val 0 0 + 1) + α⁻¹ * (g.val 0 0 + 1) * g.val 0 0
              = α⁻¹ * (g.val 0 0 * g.val 0 0 + g.val 0 0 * g.val 0 0) + α⁻¹ * (g.val 0 0 + 1) := by ring
            _ = α⁻¹ * (g.val 0 0 + 1) := by rw [hadd_self, mul_zero, zero_add]
      calc h * g * h⁻¹ = (u0 * h) * h⁻¹ := by rw [hmul]
        _ = u0 := by group
    · push Not at hc
      have ha2 : (g.val 0 0) ^ 2 = 1 := by
        rw [hc, mul_zero, sub_zero] at hd; rw [sq]; exact hd.symm
      have ha1 : g.val 0 0 = 1 := hsq_inj (by dsimp only; rw [ha2, one_pow])
      have hb : g.val 0 1 ≠ 0 := by
        intro hb0; apply hne; apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [ha1, h11.trans ha1, hc, hb0]
      obtain ⟨α, hα⟩ := hsq_surj (g.val 0 1)⁻¹
      dsimp only at hα
      have hα0 : α ≠ 0 := fun h0 => inv_ne_zero hb (by rw [← hα, h0, zero_pow two_ne_zero])
      let h : SL2 K := ⟨!![α, 0; 0, α⁻¹], by rw [Matrix.det_fin_two]; simp [hα0]⟩
      refine ⟨h, ?_⟩
      have hmul : h * g = u0 * h := by
        apply Subtype.ext; ext i j
        change (h.val * g.val) i j = (u0.val * h.val) i j
        fin_cases i <;> fin_cases j <;>
          simp [h, u0, Matrix.mul_apply, Fin.sum_univ_two, ha1, h11.trans ha1, hc]
        have h1 : α ^ 2 * g.val 0 1 = 1 := by rw [hα, inv_mul_cancel₀ hb]
        exact mul_left_cancel₀ hα0 (by
          rw [mul_inv_cancel₀ hα0, ← mul_assoc, ← sq]; exact h1)
      calc h * g * h⁻¹ = (u0 * h) * h⁻¹ := by rw [hmul]
        _ = u0 := by group
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hq_even : 2 ∣ q := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, _, hn⟩ := FiniteField.card K 2
    exact ⟨2 ^ (n.val - 1), by change Fintype.card K = _; rw [hn, ← pow_succ', Nat.sub_add_cancel n.pos]⟩
  -- Trace counts: f(a) = a + a⁻¹ on Kˣ \ {1} is 2-to-1 onto nonzero split traces!
  have htr_split : (Finset.univ.filter (fun t : K => t ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧ a + a⁻¹ = t)).card =
      (q - 2) / 2 := by
    let U := Finset.univ.filter (fun a : K => a ≠ 0 ∧ a ≠ 1)
    let T := Finset.univ.filter (fun t : K => t ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧ a + a⁻¹ = t)
    have hUcard : U.card = q - 2 := by
      have hne01 : (0 : K) ≠ 1 := zero_ne_one
      have hEq : U = Finset.univ \ ({0, 1} : Finset K) := by ext a; simp [U]
      rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_pair hne01]
    have hfib : ∀ t ∈ T, (U.filter fun a => a + a⁻¹ = t).card = 2 := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨ht0, a, ha0, hat⟩
      have ha1 : a ≠ 1 := by intro h1; subst h1; simp [hadd_self] at hat; exact ht0 hat.symm
      have hne_inv : a ≠ a⁻¹ := fun heq => ha1 (hinv_eq a ha0 (by rw [← heq, hadd_self]))
      have hEq : U.filter (fun x => x + x⁻¹ = t) = {a, a⁻¹} := by
        ext x; constructor
        · intro hx
          have hxU := (Finset.mem_filter.mp hx).1
          have hx0 : x ≠ 0 := (Finset.mem_filter.mp hxU).2.1
          have hxt : x + x⁻¹ = t := (Finset.mem_filter.mp hx).2
          have hfac : (x - a) * (x - a⁻¹) = 0 := by
            have hpoly : (x - a) * (x - a⁻¹) = x ^ 2 + (a + a⁻¹) * x + 1 := by
              have : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
              calc (x - a) * (x - a⁻¹) = x ^ 2 + (-(a + a⁻¹)) * x + a * a⁻¹ := by ring
                _ = x ^ 2 + (a + a⁻¹) * x + 1 := by rw [hneg, this]
            rw [hpoly, hat, show x ^ 2 + t * x + 1 = x * (x + x⁻¹) + x * t by
              rw [mul_add, mul_inv_cancel₀ hx0]; ring, hxt, hadd_self]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases mul_eq_zero.mp hfac with h | h
          · left; exact sub_eq_zero.mp h
          · right; exact sub_eq_zero.mp h
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, ha1⟩, hat⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero ha0,
              fun h1 => ha1 (by rw [← inv_inv a, h1, inv_one])⟩, ?_⟩
            rw [inv_inv, add_comm]; exact hat
      rw [hEq, Finset.card_pair hne_inv]
    have hpart := Finset.card_eq_sum_card_fiberwise (s := U) (t := T) (f := fun a => a + a⁻¹)
      (fun a ha => by
        rcases (Finset.mem_filter.mp ha).2 with ⟨ha0, ha1⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h0 => ha1 (hinv_eq a ha0 h0), a, ha0, rfl⟩)
    rw [hUcard, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hpart
    rcases hq_even with ⟨r, hr⟩; rw [hr] at hpart; change T.card = (q - 2) / 2; rw [hr]; omega
  have htr_ellip : (Finset.univ.filter (fun t : K => t ≠ 0 ∧ ∀ a : K, a ^ 2 + t * a + 1 ≠ 0)).card =
      q / 2 := by
    let T1 := Finset.univ.filter (fun t : K => t ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧ a + a⁻¹ = t)
    let T2 := Finset.univ.filter (fun t : K => t ≠ 0 ∧ ∀ a : K, a ^ 2 + t * a + 1 ≠ 0)
    have hdisj : Disjoint T1 T2 := Finset.disjoint_left.mpr fun t ht1 ht2 => by
      rcases (Finset.mem_filter.mp ht1).2 with ⟨_, a, ha0, hat⟩
      apply (Finset.mem_filter.mp ht2).2.2 a
      rw [← hat, show a ^ 2 + (a + a⁻¹) * a + 1 = (a ^ 2 + a ^ 2) + (a⁻¹ * a + 1) by ring,
        hadd_self, inv_mul_cancel₀ ha0, hadd_self, add_zero]
    have hunion : T1 ∪ T2 = Finset.univ \ ({0} : Finset K) := by
      ext t; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton, T1, T2, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ht0
        by_cases hex : ∃ a : K, a ^ 2 + t * a + 1 = 0
        · left; obtain ⟨a, ha⟩ := hex
          have ha0 : a ≠ 0 := by intro h0; subst h0; simp at ha
          refine ⟨ht0, a, ha0, ?_⟩
          have : a * (a + a⁻¹) = a * t := by
            rw [mul_add, mul_inv_cancel₀ ha0]
            have := eq_neg_of_add_eq_zero_left (show (a ^ 2 + 1) + t * a = 0 by linear_combination ha)
            rw [hneg] at this; rw [← sq, this, mul_comm]
          exact mul_left_cancel₀ ha0 this
        · right; push Not at hex; exact ⟨ht0, hex⟩
    have hcard_u : T1.card + T2.card = q - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]
    have hT1 : T1.card = (q - 2) / 2 := htr_split
    rw [hT1] at hcard_u
    rcases hq_even with ⟨r, hr⟩; rw [hr] at hcard_u hq_ge ⊢
    have hr1 : 1 ≤ r := by omega
    change T2.card = 2 * r / 2
    rw [show (2 * r) / 2 = r by omega]
    omega
  exact ⟨card_sl2_field, hcent, hunip_card, hunip_conj, htr_split, htr_ellip⟩

/-! ### 2. `SL_2(ℤ/4ℤ)` vs `SL_2(𝔽_4)` -/

private lemma zmod4_card :
    Nat.card (SL2 (ZMod 4)) = 48 ∧
    Nat.card (SL2 (ZMod 4) ⧸ Subgroup.center (SL2 (ZMod 4))) = 24 ∧
    Nat.card (SL2 (ZMod 4)) ≠ Nat.card (SL2 (GaloisField 2 2)) := by
  have h48 : Nat.card (SL2 (ZMod 4)) = 48 := by
    rw [Nat.card_eq_fintype_card]
    let S := Finset.univ.filter (fun t : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4 =>
      t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1)
    have hbij : Fintype.card (SL2 (ZMod 4)) = S.card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun g _ => (g.val 0 0, g.val 0 1, g.val 1 0, g.val 1 1))
        (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Matrix.det_fin_two g.val; rw [g.prop] at this; exact this.symm⟩)
        (fun g₁ _ g₂ _ h => Subtype.ext <| by
          ext i j; fin_cases i <;> fin_cases j <;> simp_all)
        (fun ⟨a, b, c, d⟩ ht =>
          ⟨⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; exact (Finset.mem_filter.mp ht).2⟩,
            Finset.mem_univ _, rfl⟩)
    rw [hbij]; decide
  have hcent2 : Nat.card (Subgroup.center (SL2 (ZMod 4))) = 2 := by
    let m1 : SL2 (ZMod 4) := ⟨!![-1, 0; 0, -1], by decide⟩
    have hEq : (Subgroup.center (SL2 (ZMod 4)) : Set (SL2 (ZMod 4))) = {1, m1} := by
      ext g; constructor
      · intro hg
        let u1 : SL2 (ZMod 4) := ⟨!![1, 1; 0, 1], by decide⟩
        let u2 : SL2 (ZMod 4) := ⟨!![1, 0; 1, 1], by decide⟩
        have hc1 := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hg) u1)
        have hc2 := congr_arg Subtype.val ((Subgroup.mem_center_iff.mp hg) u2)
        have h10 : g.val 1 0 = 0 := by
          have := congr_fun (congr_fun hc1 0) 0
          change (u1.val * g.val) 0 0 = (g.val * u1.val) 0 0 at this
          simp [u1, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have hdiag : g.val 0 0 = g.val 1 1 := by
          have := congr_fun (congr_fun hc1 0) 1
          change (u1.val * g.val) 0 1 = (g.val * u1.val) 0 1 at this
          simp [u1, Matrix.mul_apply, Fin.sum_univ_two] at this
          exact add_left_cancel (show g.val 0 1 + g.val 0 0 = g.val 0 1 + g.val 1 1 by
            rw [add_comm (g.val 0 1) (g.val 0 0)]; exact this.symm)
        have h01 : g.val 0 1 = 0 := by
          have := congr_fun (congr_fun hc2 0) 0
          change (u2.val * g.val) 0 0 = (g.val * u2.val) 0 0 at this
          simp [u2, Matrix.mul_apply, Fin.sum_univ_two] at this; exact this
        have hd := Matrix.det_fin_two g.val; rw [g.prop, h10, h01, hdiag] at hd
        have hcases : g.val 0 0 = 1 ∨ g.val 0 0 = -1 := by
          have hx : ∀ x : ZMod 4, x * x = 1 → x = 1 ∨ x = -1 := by decide
          exact hx _ (by simpa [hdiag] using hd.symm)
        rcases hcases with hx | hx
        · left; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [hx, hdiag.symm.trans hx, h01, h10]
        · right; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [m1, hx, hdiag.symm.trans hx, h01, h10]
      · rintro (rfl | rfl)
        · exact (Subgroup.center _).one_mem
        · rw [SetLike.mem_coe, Subgroup.mem_center_iff]; intro x; apply Subtype.ext; ext i j
          change (x.val * m1.val) i j = (m1.val * x.val) i j
          fin_cases i <;> fin_cases j <;> simp [m1, Matrix.mul_apply, Fin.sum_univ_two]
    have h1m : (1 : SL2 (ZMod 4)) ≠ m1 := by
      intro h; have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
      simp [m1] at this; revert this; decide
    have hsc : (({1, m1} : Finset (SL2 (ZMod 4))) : Set (SL2 (ZMod 4))) =
        (Subgroup.center (SL2 (ZMod 4)) : Set (SL2 (ZMod 4))) := by
      rw [hEq]; simp
    have hce : Nat.card (Subgroup.center (SL2 (ZMod 4))) =
        Nat.card (({1, m1} : Finset (SL2 (ZMod 4))) : Set (SL2 (ZMod 4))) := by
      rw [hsc]; rfl
    rw [hce, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair h1m]
  have h24 : Nat.card (SL2 (ZMod 4) ⧸ Subgroup.center (SL2 (ZMod 4))) = 24 := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL2 (ZMod 4)))
    rw [h48, hcent2] at hlag; omega
  have h60 : Nat.card (SL2 (GaloisField 2 2)) = 60 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    haveI : DecidableEq (GaloisField 2 2) := Classical.decEq _
    have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]; norm_num
    rw [card_sl2_field, hcard4]; norm_num
  exact ⟨h48, h24, by omega⟩

/-! ### 3. Roots of unity geometric sums and full character table orthogonality -/

private lemma rootC_pow_eq_one {m : ℕ} (hm : 0 < m) : rootC m ^ m = 1 := by
  unfold rootC
  rw [← Complex.exp_nat_mul]
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I by
    field_simp [hmc]]
  exact Complex.exp_two_pi_mul_I

private lemma rootC_inv {m : ℕ} (a : ℕ) : (rootC m ^ a)⁻¹ = rootC m ^ (-(a : ℤ)) := by
  rw [zpow_neg, zpow_natCast]

private lemma rootC_conj {m : ℕ} (e : ℤ) :
    starRingEnd ℂ (rootC m ^ e) = rootC m ^ (-e) := by
  unfold rootC
  rw [map_zpow₀, ← Complex.exp_conj]
  have hc : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) := by
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, neg_div]
  rw [hc, Complex.exp_neg, inv_zpow, ← zpow_neg]

private lemma rootC_zpow_eq_one_iff {m : ℕ} (hm : 0 < m) (s : ℤ) :
    rootC m ^ s = 1 ↔ (m : ℤ) ∣ s := by
  unfold rootC
  rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff]
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : (s : ℂ) = (n : ℂ) * (m : ℂ) := by
      have : ((s : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hn
      have h2 := mul_right_cancel₀ hpi this
      exact (div_eq_iff hmc).mp h2
    have h3 : (s : ℤ) = n * (m : ℤ) := by exact_mod_cast h1
    rw [h3, mul_comm]
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast; field_simp [hmc]

private lemma sum_rootC_zpow {m : ℕ} (hm : 0 < m) (s : ℤ) :
    ∑ a ∈ Finset.range m, (rootC m ^ s) ^ a = if (m : ℤ) ∣ s then (m : ℂ) else 0 := by
  by_cases hd : (m : ℤ) ∣ s
  · rw [if_pos hd, (rootC_zpow_eq_one_iff hm s).mpr hd]; simp
  · rw [if_neg hd]
    set z : ℂ := rootC m ^ s
    have hz1 : z ≠ 1 := fun h => hd ((rootC_zpow_eq_one_iff hm s).mp h)
    have hzm : z ^ m = 1 := by
      rw [show z = rootC m ^ s from rfl, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, rootC_pow_eq_one hm, one_zpow]
    rw [geom_sum_eq hz1, hzm, sub_self, zero_div]

private lemma half_sum_char {m : ℕ} (hm_odd : m % 2 = 1) (hm : 0 < m)
    (k k' : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < m) (hk'1 : 1 ≤ k') (hk'2 : 2 * k' < m) :
    ∑ a : Fin ((m - 1) / 2),
        (rootC m ^ ((k * (a.val + 1) : ℕ) : ℤ) + rootC m ^ (-((k * (a.val + 1) : ℕ) : ℤ))) *
        (rootC m ^ (-((k' * (a.val + 1) : ℕ) : ℤ)) + rootC m ^ ((k' * (a.val + 1) : ℕ) : ℤ)) =
      if k = k' then (m : ℂ) - 2 else -2 := by
  set f : ℕ → ℂ := fun a =>
    (rootC m ^ ((k * a : ℕ) : ℤ) + rootC m ^ (-((k * a : ℕ) : ℤ))) *
    (rootC m ^ (-((k' * a : ℕ) : ℤ)) + rootC m ^ ((k' * a : ℕ) : ℤ))
  have hsym : ∀ a : ℕ, a ≤ m → f (m - a) = f a := by
    intro a ha
    have hshift : ∀ r : ℕ, rootC m ^ ((r * (m - a) : ℕ) : ℤ) = rootC m ^ (-((r * a : ℕ) : ℤ)) := by
      intro r
      have heq : ((r * (m - a) : ℕ) : ℤ) = (r : ℤ) * (m : ℤ) + (-((r * a : ℕ) : ℤ)) := by
        rw [Nat.cast_mul, Nat.cast_sub ha, Nat.cast_mul]; ring
      rw [heq, zpow_add₀ (show rootC m ≠ 0 from Complex.exp_ne_zero _),
        mul_comm (r : ℤ) (m : ℤ), zpow_mul, zpow_natCast (rootC m) m, rootC_pow_eq_one hm, one_zpow, one_mul]
    have hshift_n : ∀ r : ℕ, rootC m ^ (-((r * (m - a) : ℕ) : ℤ)) = rootC m ^ ((r * a : ℕ) : ℤ) := by
      intro r
      have := congr_arg Inv.inv (hshift r)
      simpa only [← zpow_neg, neg_neg] using this
    simp only [f, hshift k, hshift_n k, hshift k', hshift_n k', add_comm]
  have h2sum : 2 * ∑ a : Fin ((m - 1) / 2), f (a.val + 1) = ∑ a ∈ Finset.range m, f a - f 0 := by
    have hsplit : Finset.range m = insert 0 ((Finset.Icc 1 ((m - 1) / 2)) ∪
        (Finset.Icc ((m - 1) / 2 + 1) (m - 1))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj1 : (0 : ℕ) ∉ Finset.Icc 1 ((m - 1) / 2) ∪ Finset.Icc ((m - 1) / 2 + 1) (m - 1) := by
      simp
    have hdisj2 : Disjoint (Finset.Icc 1 ((m - 1) / 2)) (Finset.Icc ((m - 1) / 2 + 1) (m - 1)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_Icc] at h1 h2; omega
    have hIcc1 : ∑ a ∈ Finset.Icc 1 ((m - 1) / 2), f a = ∑ a : Fin ((m - 1) / 2), f (a.val + 1) := by
      refine Finset.sum_bij (fun a ha => ⟨a - 1, by simp only [Finset.mem_Icc] at ha; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ heq => by
          have h := congr_arg Fin.val heq; dsimp only at h; simp only [Finset.mem_Icc] at ha₁ ha₂; omega)
        (fun b _ => ⟨b.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
        (fun a ha => by simp only [Finset.mem_Icc] at ha; rw [Nat.sub_add_cancel ha.1])
    have hIcc2 : ∑ a ∈ Finset.Icc ((m - 1) / 2 + 1) (m - 1), f a =
        ∑ a ∈ Finset.Icc 1 ((m - 1) / 2), f a := by
      refine Finset.sum_bij (fun a ha => m - a)
        (fun a ha => by simp only [Finset.mem_Icc] at ha ⊢; omega)
        (fun a₁ ha₁ a₂ ha₂ heq => by simp only [Finset.mem_Icc] at ha₁ ha₂; omega)
        (fun b hb => ⟨m - b, Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hb; omega,
          by simp only [Finset.mem_Icc] at hb; omega⟩, by simp only [Finset.mem_Icc] at hb; omega⟩)
        (fun a ha => by simp only [Finset.mem_Icc] at ha; exact (hsym a (by omega)).symm)
    rw [hsplit, Finset.sum_insert hdisj1, Finset.sum_union hdisj2, hIcc2, hIcc1]; ring
  have hfull : ∑ a ∈ Finset.range m, f a = if k = k' then 2 * (m : ℂ) else 0 := by
    have hexp : ∀ a : ℕ, f a =
        (rootC m ^ ((k : ℤ) - (k' : ℤ))) ^ a + (rootC m ^ ((k : ℤ) + (k' : ℤ))) ^ a +
        (rootC m ^ (-((k : ℤ) + (k' : ℤ)))) ^ a + (rootC m ^ ((k' : ℤ) - (k : ℤ))) ^ a := by
      intro a
      simp only [f]
      have hzp : ∀ s : ℤ, (rootC m ^ s) ^ a = rootC m ^ (s * (a : ℤ)) := fun s => by
        rw [← zpow_natCast, ← zpow_mul]
      simp only [hzp]
      have e1 : rootC m ^ ((k * a : ℕ) : ℤ) * rootC m ^ (-((k' * a : ℕ) : ℤ)) =
          rootC m ^ (((k : ℤ) - (k' : ℤ)) * (a : ℤ)) := by
        rw [← zpow_add₀ (show rootC m ≠ 0 from Complex.exp_ne_zero _)]; congr 1; push_cast; ring
      have e2 : rootC m ^ ((k * a : ℕ) : ℤ) * rootC m ^ ((k' * a : ℕ) : ℤ) =
          rootC m ^ (((k : ℤ) + (k' : ℤ)) * (a : ℤ)) := by
        rw [← zpow_add₀ (show rootC m ≠ 0 from Complex.exp_ne_zero _)]; congr 1; push_cast; ring
      have e3 : rootC m ^ (-((k * a : ℕ) : ℤ)) * rootC m ^ (-((k' * a : ℕ) : ℤ)) =
          rootC m ^ ((-((k : ℤ) + (k' : ℤ))) * (a : ℤ)) := by
        rw [← zpow_add₀ (show rootC m ≠ 0 from Complex.exp_ne_zero _)]; congr 1; push_cast; ring
      have e4 : rootC m ^ (-((k * a : ℕ) : ℤ)) * rootC m ^ ((k' * a : ℕ) : ℤ) =
          rootC m ^ (((k' : ℤ) - (k : ℤ)) * (a : ℤ)) := by
        rw [← zpow_add₀ (show rootC m ≠ 0 from Complex.exp_ne_zero _)]; congr 1; push_cast; ring
      calc (rootC m ^ ((k * a : ℕ) : ℤ) + rootC m ^ (-((k * a : ℕ) : ℤ))) *
              (rootC m ^ (-((k' * a : ℕ) : ℤ)) + rootC m ^ ((k' * a : ℕ) : ℤ))
          = rootC m ^ ((k * a : ℕ) : ℤ) * rootC m ^ (-((k' * a : ℕ) : ℤ)) +
            rootC m ^ ((k * a : ℕ) : ℤ) * rootC m ^ ((k' * a : ℕ) : ℤ) +
            rootC m ^ (-((k * a : ℕ) : ℤ)) * rootC m ^ (-((k' * a : ℕ) : ℤ)) +
            rootC m ^ (-((k * a : ℕ) : ℤ)) * rootC m ^ ((k' * a : ℕ) : ℤ) := by ring
        _ = _ := by rw [e1, e2, e3, e4]
    rw [Finset.sum_congr rfl fun a _ => hexp a, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_rootC_zpow hm, sum_rootC_zpow hm, sum_rootC_zpow hm, sum_rootC_zpow hm]
    have hnd1 : ¬((m : ℤ) ∣ (k : ℤ) + (k' : ℤ)) := fun ⟨t, ht⟩ => by
      have : 0 < t ∧ t < 1 := ⟨by nlinarith, by nlinarith⟩; omega
    have hnd2 : ¬((m : ℤ) ∣ -((k : ℤ) + (k' : ℤ))) := fun h => hnd1 (dvd_neg.mp h)
    have hiff1 : (m : ℤ) ∣ (k : ℤ) - (k' : ℤ) ↔ k = k' := by
      constructor
      · rintro ⟨t, ht⟩; by_contra hne
        by_cases hlt : k < k'
        · have : t < 0 := by nlinarith
          nlinarith
        · have hlt' : k' < k := by omega
          have htpos : 1 ≤ t := by
            by_contra hle; push Not at hle
            have : t ≤ 0 := by omega
            have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) this
            omega
          have : (m : ℤ) ≤ (m : ℤ) * t := le_mul_of_one_le_right (by omega) htpos
          omega
      · rintro rfl; simp
    have hiff2 : (m : ℤ) ∣ (k' : ℤ) - (k : ℤ) ↔ k = k' := by
      rw [show (k' : ℤ) - (k : ℤ) = -((k : ℤ) - (k' : ℤ)) by ring, dvd_neg]; exact hiff1
    rw [if_neg hnd1, if_neg hnd2]
    by_cases hkk : k = k'
    · rw [if_pos (hiff1.mpr hkk), if_pos (hiff2.mpr hkk), if_pos hkk]; ring
    · rw [if_neg (mt hiff1.mp hkk), if_neg (mt hiff2.mp hkk), if_neg hkk]; ring
  have hf0 : f 0 = 4 := by simp [f]; norm_num
  have hgoal : 2 * ∑ a : Fin ((m - 1) / 2), f (a.val + 1) =
      2 * (if k = k' then (m : ℂ) - 2 else -2) := by
    rw [h2sum, hfull, hf0]; split_ifs <;> ring
  have heq := mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hgoal
  simpa [f] using heq

private lemma half_sum_single {m : ℕ} (hm_odd : m % 2 = 1) (hm : 0 < m)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k < m) :
    ∑ a : Fin ((m - 1) / 2),
        (rootC m ^ ((k * (a.val + 1) : ℕ) : ℤ) + rootC m ^ (-((k * (a.val + 1) : ℕ) : ℤ))) = -1 := by
  set f : ℕ → ℂ := fun a =>
    rootC m ^ ((k * a : ℕ) : ℤ) + rootC m ^ (-((k * a : ℕ) : ℤ))
  have hsym : ∀ a : ℕ, a ≤ m → f (m - a) = f a := by
    intro a ha
    have heq : ((k * (m - a) : ℕ) : ℤ) = (k : ℤ) * (m : ℤ) + (-((k * a : ℕ) : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_sub ha, Nat.cast_mul]; ring
    have h1 : rootC m ^ ((k * (m - a) : ℕ) : ℤ) = rootC m ^ (-((k * a : ℕ) : ℤ)) := by
      rw [heq, zpow_add₀ (show rootC m ≠ 0 from Complex.exp_ne_zero _),
        mul_comm (k : ℤ) (m : ℤ), zpow_mul, zpow_natCast (rootC m) m, rootC_pow_eq_one hm, one_zpow, one_mul]
    have h2 : rootC m ^ (-((k * (m - a) : ℕ) : ℤ)) = rootC m ^ ((k * a : ℕ) : ℤ) := by
      have := congr_arg Inv.inv h1
      simpa only [← zpow_neg, neg_neg] using this
    simp only [f, h1, h2, add_comm]
  have h2sum : 2 * ∑ a : Fin ((m - 1) / 2), f (a.val + 1) = ∑ a ∈ Finset.range m, f a - f 0 := by
    have hsplit : Finset.range m = insert 0 ((Finset.Icc 1 ((m - 1) / 2)) ∪
        (Finset.Icc ((m - 1) / 2 + 1) (m - 1))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj1 : (0 : ℕ) ∉ Finset.Icc 1 ((m - 1) / 2) ∪ Finset.Icc ((m - 1) / 2 + 1) (m - 1) := by simp
    have hdisj2 : Disjoint (Finset.Icc 1 ((m - 1) / 2)) (Finset.Icc ((m - 1) / 2 + 1) (m - 1)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have hIcc1 : ∑ a ∈ Finset.Icc 1 ((m - 1) / 2), f a = ∑ a : Fin ((m - 1) / 2), f (a.val + 1) := by
      refine Finset.sum_bij (fun a ha => ⟨a - 1, by simp only [Finset.mem_Icc] at ha; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ heq => by have h := congr_arg Fin.val heq; dsimp only at h; simp only [Finset.mem_Icc] at ha₁ ha₂; omega)
        (fun b _ => ⟨b.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
        (fun a ha => by simp only [Finset.mem_Icc] at ha; rw [Nat.sub_add_cancel ha.1])
    have hIcc2 : ∑ a ∈ Finset.Icc ((m - 1) / 2 + 1) (m - 1), f a =
        ∑ a ∈ Finset.Icc 1 ((m - 1) / 2), f a := by
      refine Finset.sum_bij (fun a _ => m - a)
        (fun a ha => by simp only [Finset.mem_Icc] at ha ⊢; omega)
        (fun a₁ ha₁ a₂ ha₂ heq => by simp only [Finset.mem_Icc] at ha₁ ha₂; omega)
        (fun b hb => ⟨m - b, Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hb; omega,
          by simp only [Finset.mem_Icc] at hb; omega⟩, by simp only [Finset.mem_Icc] at hb; omega⟩)
        (fun a ha => by simp only [Finset.mem_Icc] at ha; exact (hsym a (by omega)).symm)
    rw [hsplit, Finset.sum_insert hdisj1, Finset.sum_union hdisj2, hIcc2, hIcc1]; ring
  have hfull : ∑ a ∈ Finset.range m, f a = 0 := by
    have hexp : ∀ a : ℕ, f a = (rootC m ^ (k : ℤ)) ^ a + (rootC m ^ (-(k : ℤ))) ^ a := fun a => by
      simp only [f, ← zpow_natCast, ← zpow_mul]; congr 2 <;> push_cast <;> ring
    rw [Finset.sum_congr rfl fun a _ => hexp a, Finset.sum_add_distrib,
      sum_rootC_zpow hm, sum_rootC_zpow hm]
    have hnd1 : ¬((m : ℤ) ∣ (k : ℤ)) := fun ⟨t, ht⟩ => by
      have : 0 < t ∧ t < 1 := ⟨by nlinarith, by nlinarith⟩; omega
    have hnd2 : ¬((m : ℤ) ∣ -(k : ℤ)) := fun h => hnd1 (dvd_neg.mp h)
    rw [if_neg hnd1, if_neg hnd2, add_zero]
  have hf0 : f 0 = 2 := by simp [f]; norm_num
  have hgoal : 2 * ∑ a : Fin ((m - 1) / 2), f (a.val + 1) = 2 * (-1) := by
    rw [h2sum, hfull, hf0]; ring
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hgoal

private lemma sum_evenCol {q : ℕ} {α : Type} [AddCommMonoid α] (f : EvenCol q → α) :
    ∑ c : EvenCol q, f c = f .one + f .unip +
      (∑ a : Fin ((q - 2) / 2), f (.split a)) + (∑ b : Fin (q / 2), f (.ellip b)) := by
  let e : Unit ⊕ Unit ⊕ Fin ((q - 2) / 2) ⊕ Fin (q / 2) ≃ EvenCol q :=
    { toFun := fun
        | .inl () => .one
        | .inr (.inl ()) => .unip
        | .inr (.inr (.inl a)) => .split a
        | .inr (.inr (.inr b)) => .ellip b
      invFun := fun
        | .one => .inl ()
        | .unip => .inr (.inl ())
        | .split a => .inr (.inr (.inl a))
        | .ellip b => .inr (.inr (.inr b))
      left_inv := by rintro (_ | _ | a | b) <;> rfl
      right_inv := by rintro (_ | _ | a | b) <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, e,
    Equiv.coe_fn_mk, add_assoc]

private lemma even_table_props (q : ℕ) (hq2 : 2 ≤ q) (hq_even : 2 ∣ q) :
    (∑ c : EvenCol q, evenClassSize q c = q * (q ^ 2 - 1)) ∧
    (1 ^ 2 * 1 + (q - 1) ^ 2 * (q / 2) + q ^ 2 * 1 + (q + 1) ^ 2 * ((q - 2) / 2) = q * (q ^ 2 - 1)) ∧
    (∀ i j : EvenRow q,
      ∑ c : EvenCol q, (evenClassSize q c : ℂ) * evenCharTable q i c * starRingEnd ℂ (evenCharTable q j c) =
      if i = j then (q * (q ^ 2 - 1) : ℂ) else 0) ∧
    (∀ c₁ c₂ : EvenCol q,
      ∑ i : EvenRow q, evenCharTable q i c₁ * starRingEnd ℂ (evenCharTable q i c₂) =
      if c₁ = c₂ then ((q * (q ^ 2 - 1) : ℂ) / (evenClassSize q c₁ : ℂ)) else 0) := by
  obtain ⟨r, rfl⟩ := hq_even
  have hr1 : 1 ≤ r := by omega
  have h2r_sub1 : 2 * r - 1 ≥ 1 := by omega
  have hsq_cast : (((2 * r) ^ 2 - 1 : ℕ) : ℂ) = (2 * (r : ℂ)) ^ 2 - 1 := by
    have h1 : 1 ≤ (2 * r) ^ 2 := by nlinarith
    rw [Nat.cast_sub h1]; push_cast; ring
  have hqm1_cast : ((2 * r - 1 : ℕ) : ℂ) = 2 * (r : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
  have hsz_sum : ∑ c : EvenCol (2 * r), evenClassSize (2 * r) c = 2 * r * ((2 * r) ^ 2 - 1) := by
    rw [sum_evenCol]
    simp only [evenClassSize, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show (2 * r - 2) / 2 = r - 1 by omega, show (2 * r) / 2 = r by omega]
    zify [show 1 ≤ (2 * r) ^ 2 by nlinarith, hr1, show 1 ≤ 2 * r by omega]
    ring
  have hdeg_sum : 1 ^ 2 * 1 + (2 * r - 1) ^ 2 * ((2 * r) / 2) + (2 * r) ^ 2 * 1 +
      (2 * r + 1) ^ 2 * ((2 * r - 2) / 2) = 2 * r * ((2 * r) ^ 2 - 1) := by
    rw [show (2 * r - 2) / 2 = r - 1 by omega, show (2 * r) / 2 = r by omega]
    zify [show 1 ≤ (2 * r) ^ 2 by nlinarith, hr1, show 1 ≤ 2 * r by omega]
    ring
  have hconj_cos : ∀ (m e : ℕ), starRingEnd ℂ (rootC m ^ e + (rootC m ^ e)⁻¹) =
      rootC m ^ (-(e : ℤ)) + rootC m ^ (e : ℤ) := fun m e => by
    rw [rootC_inv, map_add, show rootC m ^ e = rootC m ^ (e : ℤ) from (zpow_natCast _ _).symm,
      rootC_conj, rootC_conj, neg_neg]
  have halpha_half : ∀ k k' : Fin ((2 * r - 2) / 2),
      ∑ a : Fin ((2 * r - 2) / 2),
        evenCharTable (2 * r) (.alpha k) (.split a) *
        starRingEnd ℂ (evenCharTable (2 * r) (.alpha k') (.split a)) =
      if k = k' then (2 * (r : ℂ) - 1) - 2 else -2 := by
    intro k k'
    have h := half_sum_char (m := 2 * r - 1) (by omega) (by omega)
      (k.val + 1) (k'.val + 1) (by omega) (by omega) (by omega) (by omega)
    have hEq : ∑ a : Fin ((2 * r - 2) / 2),
        evenCharTable (2 * r) (.alpha k) (.split a) *
        starRingEnd ℂ (evenCharTable (2 * r) (.alpha k') (.split a)) =
      ∑ a : Fin ((2 * r - 1 - 1) / 2),
        (rootC (2 * r - 1) ^ (((k.val + 1) * (a.val + 1) : ℕ) : ℤ) +
         rootC (2 * r - 1) ^ (-(((k.val + 1) * (a.val + 1) : ℕ) : ℤ))) *
        (rootC (2 * r - 1) ^ (-(((k'.val + 1) * (a.val + 1) : ℕ) : ℤ)) +
         rootC (2 * r - 1) ^ (((k'.val + 1) * (a.val + 1) : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [evenCharTable]
      rw [hconj_cos, rootC_inv, ← zpow_natCast]
    rw [hEq, h, hqm1_cast]
    by_cases hkk : k = k'
    · subst hkk; simp
    · have hne : k.val ≠ k'.val := fun he => hkk (Fin.ext he)
      have hne1 : k.val + 1 ≠ k'.val + 1 := by omega
      simp [hkk, hne]
  have hbeta_half : ∀ j j' : Fin ((2 * r) / 2),
      ∑ b : Fin ((2 * r) / 2),
        evenCharTable (2 * r) (.beta j) (.ellip b) *
        starRingEnd ℂ (evenCharTable (2 * r) (.beta j') (.ellip b)) =
      if j = j' then (2 * (r : ℂ) + 1) - 2 else -2 := by
    intro j j'
    have h := half_sum_char (m := 2 * r + 1) (by omega) (by omega)
      (j.val + 1) (j'.val + 1) (by omega) (by omega) (by omega) (by omega)
    have hEq : ∑ b : Fin ((2 * r) / 2),
        evenCharTable (2 * r) (.beta j) (.ellip b) *
        starRingEnd ℂ (evenCharTable (2 * r) (.beta j') (.ellip b)) =
      ∑ b : Fin ((2 * r + 1 - 1) / 2),
        (rootC (2 * r + 1) ^ (((j.val + 1) * (b.val + 1) : ℕ) : ℤ) +
         rootC (2 * r + 1) ^ (-(((j.val + 1) * (b.val + 1) : ℕ) : ℤ))) *
        (rootC (2 * r + 1) ^ (-(((j'.val + 1) * (b.val + 1) : ℕ) : ℤ)) +
         rootC (2 * r + 1) ^ (((j'.val + 1) * (b.val + 1) : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [evenCharTable, map_neg, neg_mul_neg]
      rw [hconj_cos, rootC_inv, ← zpow_natCast]
    rw [hEq, h]; push_cast
    by_cases hjj : j = j'
    · subst hjj; simp
    · have hne : j.val ≠ j'.val := fun he => hjj (Fin.ext he)
      have hne1 : j.val + 1 ≠ j'.val + 1 := by omega
      simp [hjj, hne, hne1]
  have halpha_s : ∀ k : Fin ((2 * r - 2) / 2),
      ∑ a : Fin ((2 * r - 2) / 2), evenCharTable (2 * r) (.alpha k) (.split a) = -1 := by
    intro k
    have h := half_sum_single (m := 2 * r - 1) (by omega) (by omega) (k.val + 1) (by omega) (by omega)
    rw [← h]; refine Finset.sum_congr rfl fun a _ => ?_
    simp only [evenCharTable, rootC_inv, zpow_natCast]
  have hbeta_s : ∀ j : Fin ((2 * r) / 2),
      ∑ b : Fin ((2 * r) / 2), evenCharTable (2 * r) (.beta j) (.ellip b) = 1 := by
    intro j
    have h := half_sum_single (m := 2 * r + 1) (by omega) (by omega) (j.val + 1) (by omega) (by omega)
    have hEq : ∑ b : Fin ((2 * r) / 2), evenCharTable (2 * r) (.beta j) (.ellip b) =
        -(∑ b : Fin ((2 * r + 1 - 1) / 2),
          (rootC (2 * r + 1) ^ (((j.val + 1) * (b.val + 1) : ℕ) : ℤ) +
           rootC (2 * r + 1) ^ (-(((j.val + 1) * (b.val + 1) : ℕ) : ℤ)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [evenCharTable, rootC_inv, zpow_natCast]
    rw [hEq, h]; norm_num
  have hrow : ∀ i j : EvenRow (2 * r),
      ∑ c : EvenCol (2 * r), (evenClassSize (2 * r) c : ℂ) *
        evenCharTable (2 * r) i c * starRingEnd ℂ (evenCharTable (2 * r) j c) =
      if i = j then (2 * r * ((2 * r) ^ 2 - 1) : ℂ) else 0 := by
    have hr1c : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by rw [Nat.cast_sub hr1]; push_cast; ring
    have hcard_s : ((2 * r - 2) / 2 : ℕ) = r - 1 := by omega
    have hcard_e : ((2 * r) / 2 : ℕ) = r := by omega
    intro i j
    cases i <;> cases j
    · rw [sum_evenCol]; simp [evenClassSize, evenCharTable, hsq_cast, hcard_s, hcard_e, hr1c, hqm1_cast, map_ofNat]; ring
    · rw [sum_evenCol]; simp [evenClassSize, evenCharTable, hsq_cast, hcard_s, hcard_e, hr1c, hqm1_cast, map_ofNat]; ring
    · rename_i k
      rw [sum_evenCol]
      simp only [evenClassSize, evenCharTable, mul_one, one_mul, map_one, map_zero, mul_zero,
        Finset.sum_const_zero, add_zero, hsq_cast, Nat.cast_one, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat]
      have hs : ∑ a : Fin ((2 * r - 2) / 2),
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * starRingEnd ℂ (evenCharTable (2 * r) (.alpha k) (.split a)) =
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * (-1) := by
        rw [← Finset.mul_sum, ← map_sum, halpha_s, map_neg, map_one]
      rw [show (∑ a : Fin ((2 * r - 2) / 2),
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) *
            starRingEnd ℂ (rootC (2 * r - 1) ^ ((k.val + 1) * (a.val + 1)) +
              (rootC (2 * r - 1) ^ ((k.val + 1) * (a.val + 1)))⁻¹)) =
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * (-1) from hs]
      simp only [map_add, map_one, map_mul, map_natCast, map_ofNat, reduceCtorEq, ite_false]
      ring
    · rename_i j
      rw [sum_evenCol]
      simp only [evenClassSize, evenCharTable, mul_one, one_mul, map_one, map_zero, mul_zero,
        Finset.sum_const_zero, add_zero, hsq_cast, Nat.cast_one, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat, map_sub, map_natCast, map_neg]
      have he : ∑ b : Fin ((2 * r) / 2),
          2 * (r : ℂ) * ((2 * r - 1 : ℕ) : ℂ) *
            starRingEnd ℂ (evenCharTable (2 * r) (.beta j) (.ellip b)) =
          2 * (r : ℂ) * (2 * (r : ℂ) - 1) * 1 := by
        rw [← Finset.mul_sum, ← map_sum, hbeta_s, map_one, hqm1_cast]
      rw [show (∑ b : Fin ((2 * r) / 2),
          2 * (r : ℂ) * ((2 * r - 1 : ℕ) : ℂ) *
            -(starRingEnd ℂ (rootC (2 * r + 1) ^ ((j.val + 1) * (b.val + 1)) +
              (rootC (2 * r + 1) ^ ((j.val + 1) * (b.val + 1)))⁻¹))) =
          2 * (r : ℂ) * (2 * (r : ℂ) - 1) * 1 by
        simpa [evenCharTable, map_neg] using he]
      simp only [map_mul, map_natCast, map_ofNat, reduceCtorEq, ite_false]
      ring
    · rw [sum_evenCol]; simp [evenClassSize, evenCharTable, hsq_cast, hcard_s, hcard_e, hr1c, hqm1_cast, map_ofNat]; ring
    · rw [sum_evenCol]; simp [evenClassSize, evenCharTable, hsq_cast, hcard_s, hcard_e, hr1c, hqm1_cast, map_ofNat]; ring
    · rename_i k
      rw [sum_evenCol]
      simp only [evenClassSize, evenCharTable, mul_one, one_mul, map_one, map_zero, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add, hsq_cast, Nat.cast_one, Nat.cast_mul,
        Nat.cast_add, Nat.cast_ofNat]
      have hs : ∑ a : Fin ((2 * r - 2) / 2),
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * starRingEnd ℂ (evenCharTable (2 * r) (.alpha k) (.split a)) =
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * (-1) := by
        rw [← Finset.mul_sum, ← map_sum, halpha_s, map_neg, map_one]
      rw [show (∑ a : Fin ((2 * r - 2) / 2),
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) *
            starRingEnd ℂ (rootC (2 * r - 1) ^ ((k.val + 1) * (a.val + 1)) +
              (rootC (2 * r - 1) ^ ((k.val + 1) * (a.val + 1)))⁻¹)) =
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * (-1) from hs]
      simp only [map_add, map_one, map_mul, map_natCast, map_ofNat, reduceCtorEq, ite_false]
      ring
    · rename_i j
      rw [sum_evenCol]
      simp only [evenClassSize, evenCharTable, mul_one, one_mul, map_one, map_zero, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add, hsq_cast, Nat.cast_one, Nat.cast_mul,
        Nat.cast_add, Nat.cast_ofNat, map_sub, map_neg]
      have he : ∑ b : Fin ((2 * r) / 2),
          2 * (r : ℂ) * ((2 * r - 1 : ℕ) : ℂ) *
            starRingEnd ℂ (evenCharTable (2 * r) (.beta j) (.ellip b)) =
          2 * (r : ℂ) * (2 * (r : ℂ) - 1) * 1 := by
        rw [← Finset.mul_sum, ← map_sum, hbeta_s, map_one, hqm1_cast]
      have hst_e : ∑ x : Fin ((2 * r) / 2),
          2 * (r : ℂ) * ((2 * r - 1 : ℕ) : ℂ) * (-1) *
            -(starRingEnd ℂ (rootC (2 * r + 1) ^ ((j.val + 1) * (x.val + 1)) +
              (rootC (2 * r + 1) ^ ((j.val + 1) * (x.val + 1)))⁻¹)) =
          -(2 * (r : ℂ) * (2 * (r : ℂ) - 1) * 1) := by
        rw [← he, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by simp only [evenCharTable, map_neg]; ring
      rw [hst_e]
      simp only [map_mul, map_natCast, map_ofNat, reduceCtorEq, ite_false]
      ring
    · rename_i k
      rw [sum_evenCol]
      simp only [evenClassSize, evenCharTable, mul_one, one_mul, map_one, map_zero, mul_zero,
        Finset.sum_const_zero, add_zero, hsq_cast, Nat.cast_one, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat]
      have hs : ∑ a : Fin ((2 * r - 2) / 2),
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * evenCharTable (2 * r) (.alpha k) (.split a) =
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * (-1) := by rw [← Finset.mul_sum, halpha_s]
      rw [show (∑ a : Fin ((2 * r - 2) / 2),
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) *
            (rootC (2 * r - 1) ^ ((k.val + 1) * (a.val + 1)) +
              (rootC (2 * r - 1) ^ ((k.val + 1) * (a.val + 1)))⁻¹)) =
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * (-1) from hs]
      simp only [reduceCtorEq, ite_false]
      ring
    · rename_i k
      rw [sum_evenCol]
      simp only [evenClassSize, evenCharTable, mul_one, one_mul, map_one, map_zero, mul_zero,
        Finset.sum_const_zero, add_zero, hsq_cast, Nat.cast_one, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat]
      have hs : ∑ a : Fin ((2 * r - 2) / 2),
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * evenCharTable (2 * r) (.alpha k) (.split a) =
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * (-1) := by rw [← Finset.mul_sum, halpha_s]
      rw [show (∑ a : Fin ((2 * r - 2) / 2),
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) *
            (rootC (2 * r - 1) ^ ((k.val + 1) * (a.val + 1)) +
              (rootC (2 * r - 1) ^ ((k.val + 1) * (a.val + 1)))⁻¹)) =
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * (-1) from hs]
      simp only [map_mul, map_natCast, map_ofNat, reduceCtorEq, ite_false]
      rw [Finset.sum_eq_zero (fun _ _ => zero_mul _)]
      ring
    · rename_i k k'
      rw [sum_evenCol]
      simp only [evenClassSize, evenCharTable, mul_one, one_mul, map_one, map_zero, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero, hsq_cast, Nat.cast_one, Nat.cast_mul,
        Nat.cast_add, Nat.cast_ofNat, map_add, map_mul, map_ofNat, map_natCast]
      have hmid : ∑ a : Fin ((2 * r - 2) / 2),
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) *
            (rootC (2 * r - 1) ^ ((k.val + 1) * (a.val + 1)) +
              (rootC (2 * r - 1) ^ ((k.val + 1) * (a.val + 1)))⁻¹) *
            starRingEnd ℂ (rootC (2 * r - 1) ^ ((k'.val + 1) * (a.val + 1)) +
              (rootC (2 * r - 1) ^ ((k'.val + 1) * (a.val + 1)))⁻¹) =
          2 * (r : ℂ) * (2 * (r : ℂ) + 1) * (if k = k' then (2 * (r : ℂ) - 1) - 2 else -2) := by
        rw [← halpha_half k k', Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp only [evenCharTable]; ring
      simp only [← map_inv₀, ← map_add]
      rw [hmid]
      by_cases hkk : k = k'
      · subst hkk; simp; ring
      · simp [hkk]; ring
    · rw [sum_evenCol]
      simp [evenClassSize, evenCharTable, hsq_cast, map_ofNat]; ring
    · rename_i j
      rw [sum_evenCol]
      simp only [evenClassSize, evenCharTable, mul_one, one_mul, map_one, map_zero, mul_zero,
        Finset.sum_const_zero, add_zero, hsq_cast, Nat.cast_one, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat]
      have he : ∑ b : Fin ((2 * r) / 2),
          2 * (r : ℂ) * ((2 * r - 1 : ℕ) : ℂ) * evenCharTable (2 * r) (.beta j) (.ellip b) =
          2 * (r : ℂ) * (2 * (r : ℂ) - 1) * 1 := by
        rw [← Finset.mul_sum, hbeta_s, hqm1_cast]
      rw [show (∑ b : Fin ((2 * r) / 2),
          2 * (r : ℂ) * ((2 * r - 1 : ℕ) : ℂ) *
            -(rootC (2 * r + 1) ^ ((j.val + 1) * (b.val + 1)) +
              (rootC (2 * r + 1) ^ ((j.val + 1) * (b.val + 1)))⁻¹)) =
          2 * (r : ℂ) * (2 * (r : ℂ) - 1) * 1 from he]
      simp only [reduceCtorEq, ite_false]
      ring
    · rename_i j
      rw [sum_evenCol]
      simp only [evenClassSize, evenCharTable, mul_one, one_mul, map_one, map_zero, mul_zero,
        Finset.sum_const_zero, add_zero, hsq_cast, Nat.cast_one, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat, map_neg]
      have he : ∑ b : Fin ((2 * r) / 2),
          2 * (r : ℂ) * ((2 * r - 1 : ℕ) : ℂ) * evenCharTable (2 * r) (.beta j) (.ellip b) =
          2 * (r : ℂ) * (2 * (r : ℂ) - 1) * 1 := by
        rw [← Finset.mul_sum, hbeta_s, hqm1_cast]
      have hst_e : ∑ x : Fin ((2 * r) / 2),
          2 * (r : ℂ) * ((2 * r - 1 : ℕ) : ℂ) *
            -(rootC (2 * r + 1) ^ ((j.val + 1) * (x.val + 1)) +
              (rootC (2 * r + 1) ^ ((j.val + 1) * (x.val + 1)))⁻¹) * (-1) =
          -(2 * (r : ℂ) * (2 * (r : ℂ) - 1) * 1) := by
        rw [← he, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by simp only [evenCharTable]; ring
      rw [hst_e]
      simp only [map_mul, map_natCast, map_ofNat, reduceCtorEq, ite_false]
      ring
    · rw [sum_evenCol]
      simp [evenClassSize, evenCharTable, hsq_cast, map_ofNat]; ring
    · rename_i j j'
      rw [sum_evenCol]
      simp only [evenClassSize, evenCharTable, mul_one, one_mul, map_one, map_zero, mul_zero,
        zero_mul, Finset.sum_const_zero, add_zero, hsq_cast, Nat.cast_one, Nat.cast_mul,
        Nat.cast_add, Nat.cast_ofNat, map_sub, map_mul, map_ofNat, map_natCast, map_neg, neg_mul_neg]
      have hmid : ∑ b : Fin ((2 * r) / 2),
          2 * (r : ℂ) * ((2 * r - 1 : ℕ) : ℂ) *
            (-(rootC (2 * r + 1) ^ ((j.val + 1) * (b.val + 1)) +
              (rootC (2 * r + 1) ^ ((j.val + 1) * (b.val + 1)))⁻¹)) *
            -(starRingEnd ℂ (rootC (2 * r + 1) ^ ((j'.val + 1) * (b.val + 1)) +
              (rootC (2 * r + 1) ^ ((j'.val + 1) * (b.val + 1)))⁻¹)) =
          2 * (r : ℂ) * (2 * (r : ℂ) - 1) * (if j = j' then (2 * (r : ℂ) + 1) - 2 else -2) := by
        rw [← hbeta_half j j', Finset.mul_sum, hqm1_cast]
        refine Finset.sum_congr rfl fun b _ => by simp only [evenCharTable, map_neg]; ring
      rw [hmid]
      by_cases hjj : j = j'
      · subst hjj; simp; ring
      · simp [hjj]; ring
  -- Deduce column orthogonality from row orthogonality via Matrix.mul_eq_one_comm!
  have hcol : ∀ c₁ c₂ : EvenCol (2 * r),
      ∑ i : EvenRow (2 * r), evenCharTable (2 * r) i c₁ * starRingEnd ℂ (evenCharTable (2 * r) i c₂) =
      if c₁ = c₂ then ((2 * r * ((2 * r) ^ 2 - 1) : ℂ) / (evenClassSize (2 * r) c₁ : ℂ)) else 0 := by
    let eRC : EvenRow (2 * r) ≃ EvenCol (2 * r) :=
      { toFun := fun
          | .triv => .one
          | .st => .unip
          | .alpha k => .split k
          | .beta j => .ellip j
        invFun := fun
          | .one => .triv
          | .unip => .st
          | .split k => .alpha k
          | .ellip j => .beta j
        left_inv := by rintro (_ | _ | k | j) <;> rfl
        right_inv := by rintro (_ | _ | a | b) <;> rfl }
    have hG_pos : (0 : ℂ) ≠ (2 * r * ((2 * r) ^ 2 - 1) : ℂ) := by
      have hpos : 0 < 2 * r * ((2 * r) ^ 2 - 1) :=
        Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (by nlinarith : 1 < (2 * r) ^ 2))
      rw [show (2 : ℂ) * ↑r * ((2 * ↑r) ^ 2 - 1) = ((2 * r * ((2 * r) ^ 2 - 1) : ℕ) : ℂ) by
        rw [Nat.cast_mul, hsq_cast]; push_cast; ring]
      exact_mod_cast hpos.ne
    have hsz_ne : ∀ c : EvenCol (2 * r), (evenClassSize (2 * r) c : ℂ) ≠ 0 := fun c => by
      have hpos : 0 < evenClassSize (2 * r) c := by
        cases c <;> simp only [evenClassSize]
        · norm_num
        · exact Nat.sub_pos_of_lt (by nlinarith : 1 < (2 * r) ^ 2)
        · exact Nat.mul_pos (by omega) (by omega)
        · exact Nat.mul_pos (by omega) (by omega)
      exact_mod_cast hpos.ne'
    let N : ℂ := (2 * r * ((2 * r) ^ 2 - 1) : ℂ)
    let A : Matrix (EvenRow (2 * r)) (EvenRow (2 * r)) ℂ :=
      Matrix.of fun i j => evenCharTable (2 * r) i (eRC j)
    let B : Matrix (EvenRow (2 * r)) (EvenRow (2 * r)) ℂ :=
      Matrix.of fun j i => ((evenClassSize (2 * r) (eRC j) : ℂ) / N) *
        starRingEnd ℂ (evenCharTable (2 * r) i (eRC j))
    have hAB : A * B = 1 := by
      ext i j; simp only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply]
      have := hrow i j
      rw [← eRC.sum_comp] at this
      calc ∑ k : EvenRow (2 * r), evenCharTable (2 * r) i (eRC k) *
              ((evenClassSize (2 * r) (eRC k) : ℂ) / N *
                starRingEnd ℂ (evenCharTable (2 * r) j (eRC k)))
          = (∑ k : EvenRow (2 * r), (evenClassSize (2 * r) (eRC k) : ℂ) *
              evenCharTable (2 * r) i (eRC k) *
              starRingEnd ℂ (evenCharTable (2 * r) j (eRC k))) / N := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (if i = j then N else 0) / N := by rw [this]
        _ = if i = j then 1 else 0 := by
              by_cases hij : i = j
              · rw [if_pos hij, if_pos hij, div_self hG_pos.symm]
              · rw [if_neg hij, if_neg hij, zero_div]
    have hBA : B * A = 1 := _root_.mul_eq_one_comm.mp hAB
    intro c₁ c₂
    have h := congr_fun (congr_fun hBA (eRC.symm c₂)) (eRC.symm c₁)
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply,
      Equiv.apply_symm_apply] at h
    have hsum : ((evenClassSize (2 * r) c₂ : ℂ) / N) *
        ∑ i : EvenRow (2 * r), starRingEnd ℂ (evenCharTable (2 * r) i c₂) *
          evenCharTable (2 * r) i c₁ = if c₂ = c₁ then 1 else 0 := by
      rw [Finset.mul_sum]
      simpa [mul_assoc, Equiv.symm_apply_eq] using h
    have hdiv := congr_arg (fun z : ℂ => z * (N / (evenClassSize (2 * r) c₂ : ℂ))) hsum
    have hcancel : (evenClassSize (2 * r) c₂ : ℂ) / N * (N / (evenClassSize (2 * r) c₂ : ℂ)) = 1 := by
      have hNne : N ≠ 0 := hG_pos.symm
      field_simp [hsz_ne c₂, hNne]
    calc ∑ i : EvenRow (2 * r), evenCharTable (2 * r) i c₁ * starRingEnd ℂ (evenCharTable (2 * r) i c₂)
        = ∑ i : EvenRow (2 * r), starRingEnd ℂ (evenCharTable (2 * r) i c₂) *
            evenCharTable (2 * r) i c₁ := Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ((evenClassSize (2 * r) c₂ : ℂ) / N *
            ∑ i : EvenRow (2 * r), starRingEnd ℂ (evenCharTable (2 * r) i c₂) *
              evenCharTable (2 * r) i c₁) * (N / (evenClassSize (2 * r) c₂ : ℂ)) := by
            rw [mul_right_comm, hcancel, one_mul]
      _ = (if c₂ = c₁ then 1 else 0) * (N / (evenClassSize (2 * r) c₂ : ℂ)) := by rw [hsum]
      _ = if c₁ = c₂ then N / (evenClassSize (2 * r) c₁ : ℂ) else 0 := by
            by_cases h12 : c₁ = c₂ <;> simp [h12, eq_comm]
  exact ⟨hsz_sum, hdeg_sum,
    by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hrow,
    by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcol⟩

end OMAMo367990Proof

theorem OMA.solution : type_of% @OMA.S_mo_367990.main := by
  refine ⟨?_, OMAMo367990Proof.zmod4_card, OMAMo367990Proof.even_table_props, ?_⟩
  · intro K _ _ _ _
    exact OMAMo367990Proof.sl2_char2_props
  · intro q hq
    constructor
    · intro hmod
      have hm : q = 4 * ((q - 1) / 4) + 1 := by omega
      set t := (q - 1) / 4
      have h1 : (q + 1) / 2 = 2 * t + 1 := by omega
      have h2 : (q - 5) / 4 = t - 1 := by omega
      have ht1 : 1 ≤ t := by omega
      rw [h1, h2, hm]
      have hRHS : (4 * t + 1) * ((4 * t + 1) ^ 2 - 1) / 2 = 4 * t * (4 * t + 1) * (2 * t + 1) := by
        have : (4 * t + 1) * ((4 * t + 1) ^ 2 - 1) = 2 * (4 * t * (4 * t + 1) * (2 * t + 1)) := by
          zify [show 1 ≤ (4 * t + 1) ^ 2 by nlinarith]; ring
        omega
      rw [hRHS]
      zify [ht1, show 1 ≤ 4 * t + 1 by omega]; ring
    · intro hmod
      set t := (q - 3) / 4
      have hm : q = 4 * t + 3 := by omega
      have h1 : (q - 1) / 2 = 2 * t + 1 := by omega
      rw [h1, hm]
      have hRHS : (4 * t + 3) * ((4 * t + 3) ^ 2 - 1) / 2 = (4 * t + 3) * (2 * t + 1) * (4 * t + 4) := by
        have : (4 * t + 3) * ((4 * t + 3) ^ 2 - 1) = 2 * ((4 * t + 3) * (2 * t + 1) * (4 * t + 4)) := by
          zify [show 1 ≤ (4 * t + 3) ^ 2 by nlinarith]; ring
        omega
      rw [hRHS]
      zify [show 1 ≤ 4 * t + 3 by omega]; ring
