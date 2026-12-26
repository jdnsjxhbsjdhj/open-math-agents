import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R3_H2_R1

/-!
# Proof of `Green21.green_21.variants.fox_kleitman_modular.R3.H2.R1.H1`

For `k ≤ 2` over `(ZMod p)ˣ`, `k = 1` is vacuous by the distinct-coefficients hypothesis, and for
`k = 2` a monochromatic solution forces `x₁ = c * x₀` with `c = -a₀ / a₁ ≠ 1`; 3-coloring each
coset of `⟨c⟩` along its cycle of length `m ≥ 2` avoids every edge `u ~ c * u`.
-/

-- Credit: @longvvy

namespace OMA.P_Green21_green_21_variants_fox_kleitman_modular_R3_H2_R1_H1

section MainProof
open scoped Classical

theorem solution_aux : OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3_H2_R1.H1 := by
  intro k p hk_pos hk_le hp a hzero hdiff
  have : Fact p.Prime := ⟨hp⟩
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · rcases hdiff with ⟨i, j, hij⟩
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    exact absurd (by rw [hi, hj]) hij
  · have ha_ne : ∀ i : Fin 2, (a i : ZMod p) ≠ 0 := by
      intro i h0
      have hdvd : (p : ℤ) ∣ a i := (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mp h0
      have hI : ({i} : Finset (Fin 2)) = ∅ := hzero {i} (by simpa using hdvd)
      exact Finset.singleton_ne_empty i hI
    have hsum_ne : (a 0 : ZMod p) + (a 1 : ZMod p) ≠ 0 := by
      intro h0
      have hcast : ((a 0 + a 1 : ℤ) : ZMod p) = 0 := by push_cast; exact h0
      have hdvd : (p : ℤ) ∣ a 0 + a 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
      have hsum_eq : ∑ i ∈ (Finset.univ : Finset (Fin 2)), a i = a 0 + a 1 := by
        rw [Fin.sum_univ_two]
      have hI : (Finset.univ : Finset (Fin 2)) = ∅ := hzero Finset.univ (hsum_eq ▸ hdvd)
      exact Finset.univ_nonempty.ne_empty hI
    let cVal : ZMod p := -(a 0 : ZMod p) * (a 1 : ZMod p)⁻¹
    have hcVal_ne0 : cVal ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (ha_ne 0)) (inv_ne_zero (ha_ne 1))
    let c : (ZMod p)ˣ := Units.mk0 cVal hcVal_ne0
    have hc_ne1 : c ≠ 1 := by
      intro h1
      have hv : cVal = 1 := congrArg Units.val h1
      have hmul := congrArg (fun t : ZMod p => t * (a 1 : ZMod p)) hv
      dsimp only [cVal] at hmul
      rw [mul_assoc, inv_mul_cancel₀ (ha_ne 1), mul_one, one_mul] at hmul
      apply hsum_ne
      linear_combination -hmul
    let m : ℕ := orderOf c
    have hm_pos : 0 < m := orderOf_pos c
    have hm_ne1 : m ≠ 1 := fun h1 => hc_ne1 (orderOf_eq_one_iff.mp h1)
    have hm_ge2 : 2 ≤ m := by omega
    let H : Subgroup (ZMod p)ˣ := Subgroup.zpowers c
    -- Every element u lies in a unique coset uH; pick a canonical coset rep r(u) with r(u)⁻¹ * u ∈ H
    let rep : (ZMod p)ˣ → (ZMod p)ˣ := fun u =>
      Quotient.out (QuotientGroup.mk (s := H) u)
    have hrep_inv : ∀ u : (ZMod p)ˣ, (rep u)⁻¹ * u ∈ H := by
      intro u
      have hq : QuotientGroup.mk (s := H) (rep u) = QuotientGroup.mk (s := H) u :=
        Quotient.out_eq (QuotientGroup.mk (s := H) u)
      exact (QuotientGroup.eq).mp hq
    have hrep_mul_c : ∀ u : (ZMod p)ˣ, rep (u * c) = rep u := by
      intro u
      dsimp only [rep]
      congr 1
      rw [QuotientGroup.eq]
      have h1 : (u * c)⁻¹ * u = c⁻¹ := by group
      rw [h1]
      exact Subgroup.inv_mem H (Subgroup.mem_zpowers c)
    have hex_idx : ∀ u : (ZMod p)ˣ, ∃ t : ℕ, t < m ∧ (rep u)⁻¹ * u = c ^ t := by
      intro u
      rcases hrep_inv u with ⟨k, hk⟩
      have hpow : c ^ k = c ^ (k % (m : ℤ)).toNat := by
        have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
        have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (ne_of_gt hm0)
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
        have hdiv : k = (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) := (Int.mul_ediv_add_emod k m).symm
        conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
      have hlt : (k % (m : ℤ)).toNat < m := by
        have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
        have h1 : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hm0
        omega
      exact ⟨(k % (m : ℤ)).toNat, hlt, hk.symm.trans hpow⟩
    let idx : (ZMod p)ˣ → ℕ := fun u => Classical.choose (hex_idx u)
    have hidx_lt : ∀ u, idx u < m := fun u => (Classical.choose_spec (hex_idx u)).1
    have hidx_eq : ∀ u, (rep u)⁻¹ * u = c ^ idx u := fun u => (Classical.choose_spec (hex_idx u)).2
    have hidx_step : ∀ u : (ZMod p)ˣ, idx (u * c) = (idx u + 1) % m := by
      intro u
      have h1 : c ^ idx (u * c) = c ^ (idx u + 1) := by
        rw [← hidx_eq (u * c), hrep_mul_c u, ← mul_assoc, hidx_eq u, pow_succ]
      have h2 : c ^ (idx u + 1) = c ^ ((idx u + 1) % m) := (pow_mod_orderOf c (idx u + 1)).symm
      have h3 : c ^ idx (u * c) = c ^ ((idx u + 1) % m) := h1.trans h2
      have hlt1 : idx (u * c) < m := hidx_lt (u * c)
      have hlt2 : (idx u + 1) % m < m := Nat.mod_lt _ hm_pos
      exact (pow_injOn_Iio_orderOf (x := c)) hlt1 hlt2 h3
    let col : (ZMod p)ˣ → Fin 3 := fun u =>
      if idx u = m - 1 then ⟨2, by decide⟩
      else if idx u % 2 = 0 then ⟨0, by decide⟩
      else ⟨1, by decide⟩
    have hcol_ne : ∀ u : (ZMod p)ˣ, col (u * c) ≠ col u := by
      intro u
      have hlt : idx u < m := hidx_lt u
      have hst : idx (u * c) = (idx u + 1) % m := hidx_step u
      dsimp only [col]
      by_cases hlast : idx u = m - 1
      · have hzero' : idx (u * c) = 0 := by
          rw [hst, hlast, Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
        have hne_last : (0 : ℕ) ≠ m - 1 := by omega
        rw [if_pos hlast, hzero', if_neg hne_last, if_pos (by decide)]
        decide
      · have hinc : idx (u * c) = idx u + 1 := by
          rw [hst, Nat.mod_eq_of_lt (by omega)]
        by_cases hpen : idx u + 1 = m - 1
        · rw [if_neg hlast, hinc, if_pos hpen]
          split_ifs <;> decide
        · rw [if_neg hlast, hinc, if_neg hpen]
          by_cases hev : idx u % 2 = 0
          · have hodd : (idx u + 1) % 2 ≠ 0 := by omega
            rw [if_pos hev, if_neg hodd]
            decide
          · have hev' : (idx u + 1) % 2 = 0 := by omega
            rw [if_neg hev, if_pos hev']
            decide
    refine ⟨col, ?_⟩
    intro x hmono hsum
    rw [Fin.sum_univ_two] at hsum
    have hx1 : (x 1 : ZMod p) = (x 0 * c : (ZMod p)ˣ) := by
      have h1 : (a 1 : ZMod p) * (x 1 : ZMod p) = -(a 0 : ZMod p) * (x 0 : ZMod p) := by
        linear_combination hsum
      have h2 := congrArg (fun t : ZMod p => (a 1 : ZMod p)⁻¹ * t) h1
      simp only [← mul_assoc, inv_mul_cancel₀ (ha_ne 1), one_mul] at h2
      rw [h2]
      change (a 1 : ZMod p)⁻¹ * -(a 0 : ZMod p) * (x 0 : ZMod p) =
        (x 0 : ZMod p) * (-(a 0 : ZMod p) * (a 1 : ZMod p)⁻¹)
      ring
    have hx_eq : x 1 = x 0 * c := Units.ext hx1
    have hsame : col (x 0 * c) = col (x 0) := by
      rw [← hx_eq]
      exact hmono 1 0
    exact hcol_ne (x 0) hsame

end MainProof

end OMA.P_Green21_green_21_variants_fox_kleitman_modular_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3_H2_R1.H1 :=
  OMA.P_Green21_green_21_variants_fox_kleitman_modular_R3_H2_R1_H1.solution_aux
