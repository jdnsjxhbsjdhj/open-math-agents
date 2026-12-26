import OMAReductions.R_Erdos387_erdos_387_variants_guy_R1

namespace OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R2
open Finset Filter Real
open scoped Classical

/-- Lower sieve estimate with a class-dependent positive constant. -/
def H1 : Prop := ∀ᶠ k : ℕ in atTop, ∀ γ : ℕ, (∃ g : ℕ → ℕ,
    (∀ i<k, 2≤g i) ∧ (∏ i ∈ range k,g i) = k.factorial ∧
    ∀ n : ℕ, k<n → n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k+1))] →
      (∀ i<k, g i ∣ n-i) ∧ ∀ p : ℕ, p.Prime → p≤2*k → ¬p∣n.choose k) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c * ((x:ℝ) / (Real.log x)^k) ≤ (((Ioc x (2*x)).filter (fun n =>
    n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k+1))] ∧
    ∀ p : ℕ, p.Prime → p∣n.choose k → (x:ℝ)^((3:ℝ)^k)⁻¹ ≤ p))).card

/-- First moment over fixed divisors. The inner count is restricted to the
interval [d,2d) so that single reduced numerator factors cannot contribute. -/
def H2 : Prop := ∀ᶠ k : ℕ in atTop, ∀ γ : ℕ, (∃ g : ℕ → ℕ,
    (∀ i<k, 2≤g i) ∧ (∏ i ∈ range k,g i) = k.factorial ∧
    ∀ n : ℕ, k<n → n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k+1))] →
      (∀ i<k, g i ∣ n-i) ∧ ∀ p : ℕ, p.Prime → p≤2*k → ¬p∣n.choose k) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      ((∑ d ∈ Ioc (x/2) (2*x), ((((Ioc x (2*x)).filter (fun n =>
    n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k+1))] ∧
    ∀ p : ℕ, p.Prime → p∣n.choose k → (x:ℝ)^((3:ℝ)^k)⁻¹ ≤ p))).filter
        (fun n => d ≤ n ∧ n < 2*d ∧ d ∣ n.choose k)).card : ℕ) : ℝ) ≤ ε * ((x:ℝ) / (Real.log x)^k)

lemma product_dvd {k n : ℕ} {g f : ℕ → ℕ}
    (fact : (∏ i ∈ range k,g i) = k.factorial)
    (gd : ∀ i<k, g i ∣ n-i) (hf : ∀ i<k, f i ∣ (n-i)/g i) :
    (∏ i ∈ range k,f i) ∣ n.choose k := by
  have ep : (∏ i ∈ range k,(n-i)/g i)=n.choose k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
    rw [←Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range,
      ←fact,←prod_mul_distrib]
    exact prod_congr rfl (fun i hm => Nat.mul_div_cancel' (gd i (mem_range.mp hm)))
  rw [←ep]
  exact prod_dvd_prod_of_dvd _ _ fun i hi => hf i (mem_range.mp hi)

theorem main : H1 → H2 → OMA.R_Erdos387_erdos_387_variants_guy_R1.H3 := by
  intro low high
  filter_upwards [low, high] with k hl hu
  intro γ g hg
  have hc : (∃ g : ℕ → ℕ,
    (∀ i<k, 2≤g i) ∧ (∏ i ∈ range k,g i) = k.factorial ∧
    ∀ n : ℕ, k<n → n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k+1))] →
      (∀ i<k, g i ∣ n-i) ∧ ∀ p : ℕ, p.Prime → p≤2*k → ¬p∣n.choose k) := ⟨g,hg⟩
  obtain ⟨c,cp,lc⟩ := hl γ hc
  filter_upwards [lc, hu γ hc (c/2) (by positivity), eventually_ge_atTop k] with x l u kx
  let S := ((Ioc x (2*x)).filter (fun n =>
    n ≡ γ [MOD (∏ p ∈ (2*k).primesLE, p^(Nat.log p k+1))] ∧
    ∀ p : ℕ, p.Prime → p∣n.choose k → (x:ℝ)^((3:ℝ)^k)⁻¹ ≤ p))
  let B := S.filter (fun n => ∃ f : ℕ → ℕ, (∀ i<k, f i∣(n-i)/g i) ∧
      (∃ i<k, ∃ j<k, i≠j ∧ 1<f i ∧ 1<f j) ∧
      n < 2*(∏ i ∈ range k,f i) ∧ (∏ i ∈ range k,f i)≤n)
  let A := fun d : ℕ => S.filter (fun n => d ≤ n ∧ n < 2*d ∧ d ∣ n.choose k)
  let D := Ioc (x/2) (2*x)
  change 10*B.card ≤ 9*S.card
  have sub : B ⊆ D.biUnion A := by
    intro n hn
    obtain ⟨hs,f,hf,_,lo,up⟩ := mem_filter.mp hn
    obtain ⟨hx,hm,_⟩ := mem_filter.mp hs
    obtain ⟨xn,nx⟩ := mem_Ioc.mp hx
    have gd := (hg.2.2 n (kx.trans_lt xn) hm).1
    exact mem_biUnion.mpr ⟨∏ i ∈ range k,f i, mem_Ioc.mpr ⟨by omega,up.trans nx⟩,
      mem_filter.mpr ⟨hs,up,lo,product_dvd hg.2.1 gd hf⟩⟩
  have bound : B.card ≤ ∑ d ∈ D, (A d).card :=
    (card_le_card sub).trans card_biUnion_le
  change ((∑ d ∈ D, (A d).card : ℕ) : ℝ) ≤ c/2 * ((x:ℝ) / (Real.log x)^k) at u
  change c * ((x:ℝ) / (Real.log x)^k) ≤ (S.card : ℝ) at l
  have half : 2 * (∑ d ∈ D, (A d).card) ≤ S.card := by
    exact_mod_cast (show 2 * ((∑ d ∈ D, (A d).card : ℕ) : ℝ) ≤ (S.card : ℝ) by linarith)
  omega

end OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R2
