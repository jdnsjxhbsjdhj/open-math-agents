import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Pell-box bound for dyadic coprime solutions to a * u^2 = b * v^2 + h:
for each fixed pair (a, b), two distinct solutions (u1, v1) and (u2, v2) in
[U, 2U) x [V, 2V) cannot lie in the same residue class modulo h, because their
quotient produces a Pell unit X0 + Y0 * sqrt(a * b) >= 2 whereas
(u2 * sqrt(a) + v2 * sqrt(b)) / (u1 * sqrt(a) + v1 * sqrt(b)) < 2. -/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2
open Finset
open scoped BigOperators

private lemma pell_box_no_pair {a b U V h u₁ v₁ u₂ v₂ : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : 1 ≤ h)
    (hu₁_lo : U ≤ u₁) (hu₂_hi : u₂ < 2 * U)
    (hv₁_lo : V ≤ v₁) (hv₂_hi : v₂ < 2 * V)
    (heq₁ : a * u₁ ^ 2 = b * v₁ ^ 2 + h)
    (heq₂ : a * u₂ ^ 2 = b * v₂ ^ 2 + h)
    (hlt : u₁ < u₂)
    (hmod_u : u₁ % h = u₂ % h)
    (hmod_v : v₁ % h = v₂ % h) : False := by
  have hv_lt : v₁ < v₂ := by
    have hsq : b * v₁ ^ 2 < b * v₂ ^ 2 := by
      have : u₁ ^ 2 < u₂ ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      have hmul : a * u₁ ^ 2 < a * u₂ ^ 2 := Nat.mul_lt_mul_of_pos_left this (by omega)
      omega
    have hvsq : v₁ ^ 2 < v₂ ^ 2 := lt_of_mul_lt_mul_left hsq (Nat.zero_le b)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hvsq
  have hcross_lt : u₂ * v₁ < u₁ * v₂ := by
    have hdiff : a * (u₂ * v₁) ^ 2 < a * (u₁ * v₂) ^ 2 := by
      have h1 : a * (u₁ * v₂) ^ 2 = (a * u₁ ^ 2) * v₂ ^ 2 := by ring
      have h2 : a * (u₂ * v₁) ^ 2 = (a * u₂ ^ 2) * v₁ ^ 2 := by ring
      rw [h1, h2, heq₁, heq₂]
      have hvsq : v₁ ^ 2 < v₂ ^ 2 := Nat.pow_lt_pow_left hv_lt (by norm_num)
      have hmul : h * v₁ ^ 2 < h * v₂ ^ 2 := Nat.mul_lt_mul_of_pos_left hvsq (by omega)
      have hring1 : (b * v₁ ^ 2 + h) * v₂ ^ 2 = b * v₁ ^ 2 * v₂ ^ 2 + h * v₂ ^ 2 := by ring
      have hring2 : (b * v₂ ^ 2 + h) * v₁ ^ 2 = b * v₁ ^ 2 * v₂ ^ 2 + h * v₁ ^ 2 := by ring
      omega
    have hsq : (u₂ * v₁) ^ 2 < (u₁ * v₂) ^ 2 := lt_of_mul_lt_mul_left hdiff (Nat.zero_le a)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  have hdiag_lt : b * v₁ * v₂ < a * u₁ * u₂ := by
    have hsq : (b * v₁ * v₂) ^ 2 < (a * u₁ * u₂) ^ 2 := by
      have h1 : (a * u₁ * u₂) ^ 2 = (a * u₁ ^ 2) * (a * u₂ ^ 2) := by ring
      have h2 : (b * v₁ * v₂) ^ 2 = (b * v₁ ^ 2) * (b * v₂ ^ 2) := by ring
      rw [h1, h2, heq₁, heq₂]
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  have hdu : h ∣ u₂ - u₁ := by
    refine ⟨u₂ / h - u₁ / h, ?_⟩
    have h1 := Nat.div_add_mod u₁ h
    have h2 := Nat.div_add_mod u₂ h
    have hle : u₁ / h ≤ u₂ / h := Nat.div_le_div_right (le_of_lt hlt)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdv : h ∣ v₂ - v₁ := by
    refine ⟨v₂ / h - v₁ / h, ?_⟩
    have h1 := Nat.div_add_mod v₁ h
    have h2 := Nat.div_add_mod v₂ h
    have hle : v₁ / h ≤ v₂ / h := Nat.div_le_div_right (le_of_lt hv_lt)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hY_dvd : (h : ℤ) ∣ (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ := by
    have hrew : (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ =
        (u₁ : ℤ) * ((v₂ - v₁ : ℕ) : ℤ) - ((u₂ - u₁ : ℕ) : ℤ) * v₁ := by
      have hv : ((v₂ - v₁ : ℕ) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) := by omega
      have hu : ((u₂ - u₁ : ℕ) : ℤ) = (u₂ : ℤ) - (u₁ : ℤ) := by omega
      rw [hv, hu]; ring
    rw [hrew]
    have hduZ : (h : ℤ) ∣ ((u₂ - u₁ : ℕ) : ℤ) := by exact_mod_cast hdu
    have hdvZ : (h : ℤ) ∣ ((v₂ - v₁ : ℕ) : ℤ) := by exact_mod_cast hdv
    exact dvd_sub (dvd_mul_of_dvd_right hdvZ _) (dvd_mul_of_dvd_left hduZ _)
  have hX_dvd : (h : ℤ) ∣ (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ := by
    have hrew : (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ =
        (a : ℤ) * u₁ * ((u₂ - u₁ : ℕ) : ℤ) + (h : ℤ) - (b : ℤ) * v₁ * ((v₂ - v₁ : ℕ) : ℤ) := by
      have hv : ((v₂ - v₁ : ℕ) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) := by omega
      have hu : ((u₂ - u₁ : ℕ) : ℤ) = (u₂ : ℤ) - (u₁ : ℤ) := by omega
      have he1 : (a : ℤ) * (u₁ : ℤ) ^ 2 = (b : ℤ) * (v₁ : ℤ) ^ 2 + (h : ℤ) := by exact_mod_cast heq₁
      rw [hv, hu]; linarith [he1]
    rw [hrew]
    have hduZ : (h : ℤ) ∣ ((u₂ - u₁ : ℕ) : ℤ) := by exact_mod_cast hdu
    have hdvZ : (h : ℤ) ∣ ((v₂ - v₁ : ℕ) : ℤ) := by exact_mod_cast hdv
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hduZ _) (dvd_refl _)) (dvd_mul_of_dvd_right hdvZ _)
  rcases hX_dvd with ⟨X₀, hX₀⟩
  rcases hY_dvd with ⟨Y₀, hY₀⟩
  have hX₀_pos : 1 ≤ X₀ := by
    have hpos : (0 : ℤ) < (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ := by
      have : (b : ℤ) * v₁ * v₂ < (a : ℤ) * u₁ * u₂ := by exact_mod_cast hdiag_lt
      linarith only [this]
    have hh_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
    have hgt : (0 : ℤ) < X₀ := by nlinarith only [hpos, hh_pos, hX₀]
    omega
  have hY₀_pos : 1 ≤ Y₀ := by
    have hpos : (0 : ℤ) < (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ := by
      have : (u₂ : ℤ) * v₁ < (u₁ : ℤ) * v₂ := by exact_mod_cast hcross_lt
      linarith only [this]
    have hh_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
    have hgt : (0 : ℤ) < Y₀ := by nlinarith only [hpos, hh_pos, hY₀]
    omega
  set sa : ℝ := Real.sqrt (a : ℝ)
  set sb : ℝ := Real.sqrt (b : ℝ)
  have hsa_sq : sa ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hsb_sq : sb ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  have hsa_ge1 : (1 : ℝ) ≤ sa := by
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    simpa [sa] using Real.sqrt_le_sqrt haR
  have hsb_ge1 : (1 : ℝ) ≤ sb := by
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    simpa [sb] using Real.sqrt_le_sqrt hbR
  have hX₀R : (a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) = (h : ℝ) * (X₀ : ℝ) := by
    exact_mod_cast hX₀
  have hY₀R : (u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ) = (h : ℝ) * (Y₀ : ℝ) := by
    exact_mod_cast hY₀
  have heq₁R : (a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2 = (h : ℝ) := by
    have : (a : ℝ) * (u₁ : ℝ) ^ 2 = (b : ℝ) * (v₁ : ℝ) ^ 2 + (h : ℝ) := by exact_mod_cast heq₁
    linarith
  have hid :
      (h : ℝ) * (((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb)) =
        (h : ℝ) * ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by
    calc
      (h : ℝ) * (((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb))
        = ((h : ℝ) * (X₀ : ℝ) + ((h : ℝ) * (Y₀ : ℝ)) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by
          ring
      _ = ((a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
            ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (sa * sb)) *
            ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by
          rw [← hX₀R, ← hY₀R]
      _ = ((a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2) * ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by
          linear_combination
            ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (u₁ : ℝ) * sb * hsa_sq +
            ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (v₁ : ℝ) * sa * hsb_sq
      _ = (h : ℝ) * ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by rw [heq₁R]
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  have hmul : ((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) =
      (u₂ : ℝ) * sa + (v₂ : ℝ) * sb := mul_left_cancel₀ hhR hid
  have hunit_ge2 : (2 : ℝ) ≤ (X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb) := by
    have hX1 : (1 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX₀_pos
    have hY1 : (1 : ℝ) ≤ (Y₀ : ℝ) := by exact_mod_cast hY₀_pos
    have hsab : (1 : ℝ) ≤ sa * sb := by nlinarith only [hsa_ge1, hsb_ge1]
    nlinarith only [hX1, hY1, hsab]
  have hsum_nn : (0 : ℝ) ≤ (u₁ : ℝ) * sa + (v₁ : ℝ) * sb := by positivity
  have hge : 2 * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) ≤ (u₂ : ℝ) * sa + (v₂ : ℝ) * sb := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hunit_ge2 hsum_nn
  have hu_lt : (u₂ : ℝ) < 2 * (u₁ : ℝ) := by exact_mod_cast (show u₂ < 2 * u₁ by omega)
  have hv_lt2 : (v₂ : ℝ) < 2 * (v₁ : ℝ) := by exact_mod_cast (show v₂ < 2 * v₁ by omega)
  have hsa_pos : (0 : ℝ) < sa := by linarith only [hsa_ge1]
  have hsb_pos : (0 : ℝ) < sb := by linarith only [hsb_ge1]
  nlinarith only [hge, hu_lt, hv_lt2, hsa_pos, hsb_pos]

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2

open Finset OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2
open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro X U V h hX hU hV hh
  dsimp only
  set ABbox := (Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))
  set S := (ABbox ×ˢ ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
    Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h
  have hpart : S.card = ∑ ab ∈ ABbox, (S.filter fun t => t.1 = ab).card := by
    rw [← card_biUnion]
    · congr 1
      ext t
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro ht
        have hmem := (mem_product.mp (mem_filter.mp ht).1).1
        exact ⟨t.1, hmem, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩
        exact ht
    · intro ab₁ _ ab₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t h₁ h₂
      exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hfib : ∀ ab ∈ ABbox, (S.filter fun t => t.1 = ab).card ≤ h ^ 2 := by
    intro ab hab
    set F := S.filter fun t => t.1 = ab
    have ha_pos : 1 ≤ ab.1 := (mem_Icc.mp (mem_product.mp hab).1).1
    have hb_pos : 1 ≤ ab.2 := (mem_Icc.mp (mem_product.mp hab).2).1
    let modMap : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun t => (t.2.1 % h, t.2.2 % h)
    have hinj : Set.InjOn modMap F := by
      intro t₁ ht₁ t₂ ht₂ hmod
      by_contra hne
      have hf₁ := mem_filter.mp ht₁
      have hf₂ := mem_filter.mp ht₂
      have hs₁ := mem_filter.mp hf₁.1
      have hs₂ := mem_filter.mp hf₂.1
      have h1eq : t₁.1 = t₂.1 := hf₁.2.trans hf₂.2.symm
      have heq₁ : ab.1 * t₁.2.1 ^ 2 = ab.2 * t₁.2.2 ^ 2 + h := by
        have := hs₁.2.2; rwa [hf₁.2] at this
      have heq₂ : ab.1 * t₂.2.1 ^ 2 = ab.2 * t₂.2.2 ^ 2 + h := by
        have := hs₂.2.2; rwa [hf₂.2] at this
      have hbox₁ := mem_product.mp (mem_product.mp hs₁.1).2
      have hbox₂ := mem_product.mp (mem_product.mp hs₂.1).2
      have hu₁_ico := mem_Ico.mp hbox₁.1
      have hv₁_ico := mem_Ico.mp hbox₁.2
      have hu₂_ico := mem_Ico.mp hbox₂.1
      have hv₂_ico := mem_Ico.mp hbox₂.2
      have hu_ne : t₁.2.1 ≠ t₂.2.1 := by
        intro hueq
        have hvsq : ab.2 * t₁.2.2 ^ 2 = ab.2 * t₂.2.2 ^ 2 := by
          rw [hueq] at heq₁; omega
        have hveq : t₁.2.2 = t₂.2.2 := by
          have : t₁.2.2 ^ 2 = t₂.2.2 ^ 2 := Nat.eq_of_mul_eq_mul_left (by omega) hvsq
          exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp this
        rcases t₁ with ⟨p₁, ⟨u₁, v₁⟩⟩
        rcases t₂ with ⟨p₂, ⟨u₂, v₂⟩⟩
        simp only at h1eq hueq hveq
        exact hne (by simp [h1eq, hueq, hveq])
      have hmod' := Prod.mk.inj hmod
      rcases lt_or_gt_of_ne hu_ne with hlt | hgt
      · exact pell_box_no_pair ha_pos hb_pos hh hu₁_ico.1 hu₂_ico.2 hv₁_ico.1 hv₂_ico.2
          heq₁ heq₂ hlt hmod'.1 hmod'.2
      · exact pell_box_no_pair ha_pos hb_pos hh hu₂_ico.1 hu₁_ico.2 hv₂_ico.1 hv₁_ico.2
          heq₂ heq₁ hgt hmod'.1.symm hmod'.2.symm
    have himg : F.image modMap ⊆ (range h) ×ˢ (range h) := by
      intro p hp
      rcases mem_image.mp hp with ⟨t, _, rfl⟩
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
        mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    calc
      F.card = (F.image modMap).card := (card_image_iff.mpr hinj).symm
      _ ≤ ((range h) ×ˢ (range h)).card := card_le_card himg
      _ = h ^ 2 := by rw [card_product, card_range]; ring
  have hcard_nat : S.card ≤ ABbox.card * h ^ 2 := by
    calc
      S.card = ∑ ab ∈ ABbox, (S.filter fun t => t.1 = ab).card := hpart
      _ ≤ ∑ _ab ∈ ABbox, h ^ 2 := sum_le_sum hfib
      _ = ABbox.card * h ^ 2 := by rw [sum_const, smul_eq_mul]
  have hAB_nat : ABbox.card * (U * V) ^ 2 ≤ X ^ 2 := by
    have hAB : ABbox.card = (X / U ^ 2) * (X / V ^ 2) := by
      dsimp [ABbox]
      rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
    rw [hAB]
    calc
      (X / U ^ 2) * (X / V ^ 2) * (U * V) ^ 2
        = ((X / U ^ 2) * U ^ 2) * ((X / V ^ 2) * V ^ 2) := by ring
      _ ≤ X * X := Nat.mul_le_mul (Nat.div_mul_le_self X (U ^ 2)) (Nat.div_mul_le_self X (V ^ 2))
      _ = X ^ 2 := by ring
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hS_mul : (S.card : ℝ) * ((U : ℝ) * V) ^ 2 ≤ (h : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
    have hnat : S.card * (U * V) ^ 2 ≤ h ^ 2 * X ^ 2 := by
      calc
        S.card * (U * V) ^ 2 ≤ (ABbox.card * h ^ 2) * (U * V) ^ 2 :=
          Nat.mul_le_mul_right _ hcard_nat
        _ = h ^ 2 * (ABbox.card * (U * V) ^ 2) := by ring
        _ ≤ h ^ 2 * X ^ 2 := Nat.mul_le_mul_left _ hAB_nat
    exact_mod_cast hnat
  change (S.card : ℝ) ≤ (h : ℝ) ^ 2 * (X : ℝ) ^ 2 / ((U : ℝ) * V) ^ 2
  rwa [le_div_iff₀ (by positivity)]
