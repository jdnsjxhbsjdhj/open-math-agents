import OMAReductions.R_Erdos387_erdos_387_variants_guy_R1_H3_R1

namespace OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R1_H2_R1
open Finset Filter Real
open scoped Classical

/-- Lower-bound sieve of dimension k, with progression-dependent constant. -/
def H1 : Prop := ∀ᶠ k : ℕ in atTop, ∀ (γ : ℕ) (g : ℕ → ℕ), ((∀ i < k, 2 ≤ g i) ∧ (∏ i ∈ range k, g i) = k.factorial ∧
  ∀ n : ℕ, k < n → n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k + 1))] →
    (∀ i < k, g i ∣ n-i) ∧ ∀ p : ℕ, p.Prime → p ≤ 2*k → ¬ p ∣ n.choose k) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
    c*x ≤ ((((Ioc x (2*x)).filter fun n => n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k + 1))] ∧
                ∀ p : ℕ, p.Prime → p ∣ n.choose k → (x:ℝ)^((3:ℝ)^k)⁻¹ ≤ p)).card:ℝ) * (Real.log x)^k

/-- For each distinguished shift, the bilinear count is little-o of
x/(log x)^k. This estimate is independent of any lower sieve bound. -/
def H2 : Prop := ∀ᶠ k : ℕ in atTop, ∀ (γ : ℕ) (g : ℕ → ℕ), ((∀ i < k, 2 ≤ g i) ∧ (∏ i ∈ range k, g i) = k.factorial ∧
  ∀ n : ℕ, k < n → n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k + 1))] →
    (∀ i < k, g i ∣ n-i) ∧ ∀ p : ℕ, p.Prime → p ≤ 2*k → ¬ p ∣ n.choose k) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ∀ i < k,
    ((((range (2*x+1) ×ˢ range (2*x+1)).filter fun z =>
          let n := i + g i * (z.1 * z.2)
          n ∈ ((Ioc x (2*x)).filter fun n => n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k + 1))] ∧
                ∀ p : ℕ, p.Prime → p ∣ n.choose k → (x:ℝ)^((3:ℝ)^k)⁻¹ ≤ p) ∧
          (x:ℝ)^(35/100:ℝ) ≤ z.1 ∧ (z.1:ℝ) < (x:ℝ)^(51/100:ℝ) ∧
          ∃ b : ℕ, b ∣ (∏ j ∈ (range k).erase i, (n-j)/g j) ∧
            n < 2*(z.1*b) ∧ z.1*b ≤ n)).card:ℝ) * (Real.log x)^k ≤ ε*x

theorem main : H1 → H2 → OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R1.H2 := by
  intro lower upper
  unfold OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R1.H2
  filter_upwards [lower, upper, eventually_ge_atTop 1] with k hl hu hk
  intro γ g hg
  obtain ⟨c, hc, hlow⟩ := hl γ g hg
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  filter_upwards [hlow, hu γ g hg (c/(40*k)) (by positivity),
    eventually_ge_atTop k, eventually_ge_atTop 2] with x hL hU hx hx2
  let S : Finset ℕ := ((Ioc x (2*x)).filter fun n => n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k + 1))] ∧
          ∀ p : ℕ, p.Prime → p ∣ n.choose k → (x:ℝ)^((3:ℝ)^k)⁻¹ ≤ p)
  let P := fun i : ℕ => ((range (2*x+1) ×ˢ range (2*x+1)).filter fun z =>
          let n := i + g i * (z.1 * z.2)
          n ∈ S ∧
          (x:ℝ)^(35/100:ℝ) ≤ z.1 ∧ (z.1:ℝ) < (x:ℝ)^(51/100:ℝ) ∧
          ∃ b : ℕ, b ∣ (∏ j ∈ (range k).erase i, (n-j)/g j) ∧
            n < 2*(z.1*b) ∧ z.1*b ≤ n)
  let A := fun i => (P i).image (fun z => i + g i * (z.1*z.2))
  dsimp only
  apply le_trans (Nat.mul_le_mul_left 40 (card_le_card (t := (range k).biUnion A) ?_))
  · have bound : (( (range k).biUnion A).card : ℝ) * (Real.log x)^k ≤
        (k:ℝ) * (c/(40*k)*x) := by
      have logpos := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx2)
      calc
        _ ≤ (∑ i ∈ range k, ((A i).card:ℝ)) * (Real.log x)^k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_biUnion_le
        _ = ∑ i ∈ range k, ((A i).card:ℝ) * (Real.log x)^k := sum_mul _ _ _
        _ ≤ ∑ _i ∈ range k, c/(40*k)*x := by
          apply sum_le_sum
          intro i hi
          refine le_trans ?_ (hU i (mem_range.mp hi))
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          change ((A i).card : ℝ) ≤ ((P i).card : ℝ)
          exact_mod_cast (show (A i).card ≤ (P i).card from card_image_le)
        _ = _ := by simp
    have e : (k:ℝ) * (c/(40*k)*x) = c*x/40 := by field_simp
    rw [e] at bound
    have logpos := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx2)
    have result : 40 * (((range k).biUnion A).card:ℝ) ≤ 9 * ((S).card:ℝ) := by
      apply le_of_mul_le_mul_right _ (show 0 < (Real.log x)^k by positivity)
      linarith [show 0 ≤ c*(x:ℝ) by positivity]
    change 40 * ((range k).biUnion A).card ≤ 9 * S.card
    exact_mod_cast result
  · intro n hn
    obtain ⟨hs, f, hf, _, htop, hbot, hcap, i, hi, hlarge⟩ := mem_filter.mp hn
    obtain ⟨hint, hmod, _⟩ := mem_filter.mp hs
    obtain ⟨xn, nx⟩ := mem_Ioc.mp hint
    have gd := (hg.2.2 n (by omega) hmod).1 i hi
    obtain ⟨m, hm⟩ := hf i hi
    have eq : i + g i * (f i*m) = n := by
      rw [← hm, Nat.mul_div_cancel' gd]
      omega
    have gp := hg.1 i hi
    have pos : 0 < f i*m := Nat.pos_of_ne_zero (by
      intro hz
      rw [hz, mul_zero] at eq
      omega)
    have small : f i*m ≤ 2*x := by
      have := Nat.mul_le_mul_right (f i*m) (show 1 ≤ g i by omega)
      rw [one_mul] at this
      omega
    have fi := Nat.le_of_dvd pos (dvd_mul_right (f i) m)
    have mi := Nat.le_of_dvd pos (dvd_mul_left m (f i))
    refine mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_image.mpr ⟨(f i,m), ?_, eq⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    dsimp only
    rw [eq]
    refine ⟨hs, hlarge, hcap i hi, ∏ j ∈ (range k).erase i, f j, ?_, ?_⟩
    · exact Finset.prod_dvd_prod_of_dvd _ _ fun j hj => hf j (mem_range.mp (mem_of_mem_erase hj))
    · rw [mul_prod_erase _ _ (mem_range.mpr hi)]
      exact ⟨htop, hbot⟩

end OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R1_H2_R1
