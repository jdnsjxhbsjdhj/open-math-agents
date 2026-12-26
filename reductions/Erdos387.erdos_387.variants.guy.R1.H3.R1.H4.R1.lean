import OMAReductions.R_Erdos387_erdos_387_variants_guy_R1_H3_R1

namespace OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R1_H4_R1
open Finset Filter Real
open scoped Classical

/-- Crossing a threshold by a minimal divisor gives either a short divisor
or a single large prime. -/
def H1 : Prop := ∀ T : ℝ, 1 < T → ∀ m : ℕ, T ≤ m →
    ∃ d : ℕ, d ∣ m ∧ T ≤ d ∧ ((d : ℝ) < T ^ 2 ∨ d.Prime)

theorem crossing : H1 := by
  intro T ht m hm
  have hex : ∃ d : ℕ, d ∣ m ∧ T ≤ d := ⟨m, dvd_refl _, hm⟩
  let d := Nat.find hex
  obtain ⟨hd, htd⟩ := Nat.find_spec hex
  refine ⟨d, hd, htd, ?_⟩
  by_cases hp : d.Prime
  · exact Or.inr hp
  left
  have hd1 : 1 < d := by exact_mod_cast (ht.trans_le htd : (1 : ℝ) < d)
  have hl : d.minFac < d := (Nat.not_prime_iff_minFac_lt hd1).mp hp
  have h2 := (Nat.minFac_prime (show d ≠ 1 by omega)).two_le
  have small : ∀ b : ℕ, b ∣ d → b < d → (b : ℝ) < T := by
    intro b hb hlt
    exact lt_of_not_ge fun h => (Nat.find_min hex hlt) ⟨hb.trans hd, h⟩
  have hq := small (d / d.minFac) (Nat.div_dvd_of_dvd (Nat.minFac_dvd d))
    (Nat.div_lt_self (by omega) h2)
  have he : (d : ℝ) = (d.minFac : ℝ) * (d / d.minFac : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm
  rw [he, sq]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (small _ (Nat.minFac_dvd d) hl).le hq (Nat.cast_nonneg _) (by linarith)

/-- Two selected primes lie within a multiplicative factor D. -/
def H2 : Prop := ∀ᶠ k : ℕ in atTop, ∀ γ : ℕ, ∀ g : ℕ → ℕ, ((∀ i < k, 2 ≤ g i) ∧
    (∏ i ∈ range k, g i) = k.factorial ∧
    ∀ n : ℕ, k < n → n ≡ γ [MOD (∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1))] →
      (∀ i < k, g i ∣ n - i) ∧ ∀ p : ℕ, p.Prime → p ≤ 2 * k → ¬ p ∣ n.choose k) →
  ∀ᶠ x : ℕ in atTop,
    let S := (Ioc x (2 * x)).filter (fun n =>
      n ≡ γ [MOD (∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1))] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ ≤ p)
    let T := (x : ℝ) ^ ((100 * (k : ℝ))⁻¹)
    let D := (x : ℝ) ^ ((100 * (k : ℝ) ^ 2)⁻¹)
    80 * (S.filter (fun n => ∃ p a : ℕ → ℕ,
      (∀ i < k, (p i = 1 ∨ ((p i).Prime ∧ T ≤ p i)) ∧
        (a i : ℝ) < T ^ 3 ∧ p i * a i ∣ (n - i) / g i ∧
        ((p i * a i : ℕ) : ℝ) < (x : ℝ) ^ (35 / 100 : ℝ)) ∧
      n < 2 * (∏ i ∈ range k, p i * a i) ∧ (∏ i ∈ range k, p i * a i) ≤ n ∧
      (∃ i < k, ∃ j < k, i ≠ j ∧ 1 < p i ∧ p i ≤ p j ∧ (p j : ℝ) ≤ D * p i))).card ≤ 9 * S.card

/-- All selected primes are pairwise separated. -/
def H3 : Prop := ∀ᶠ k : ℕ in atTop, ∀ γ : ℕ, ∀ g : ℕ → ℕ, ((∀ i < k, 2 ≤ g i) ∧
    (∏ i ∈ range k, g i) = k.factorial ∧
    ∀ n : ℕ, k < n → n ≡ γ [MOD (∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1))] →
      (∀ i < k, g i ∣ n - i) ∧ ∀ p : ℕ, p.Prime → p ≤ 2 * k → ¬ p ∣ n.choose k) →
  ∀ᶠ x : ℕ in atTop,
    let S := (Ioc x (2 * x)).filter (fun n =>
      n ≡ γ [MOD (∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1))] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ ≤ p)
    let T := (x : ℝ) ^ ((100 * (k : ℝ))⁻¹)
    let D := (x : ℝ) ^ ((100 * (k : ℝ) ^ 2)⁻¹)
    80 * (S.filter (fun n => ∃ p a : ℕ → ℕ,
      (∀ i < k, (p i = 1 ∨ ((p i).Prime ∧ T ≤ p i)) ∧
        (a i : ℝ) < T ^ 3 ∧ p i * a i ∣ (n - i) / g i ∧
        ((p i * a i : ℕ) : ℝ) < (x : ℝ) ^ (35 / 100 : ℝ)) ∧
      n < 2 * (∏ i ∈ range k, p i * a i) ∧ (∏ i ∈ range k, p i * a i) ≤ n ∧
      ¬ (∃ i < k, ∃ j < k, i ≠ j ∧ 1 < p i ∧ p i ≤ p j ∧ (p j : ℝ) ≤ D * p i))).card ≤ 9 * S.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R1.H4 := by
  intro split near far
  filter_upwards [near, far, eventually_ge_atTop 1] with k hn hf hk
  intro γ g hg
  filter_upwards [hn γ g hg, hf γ g hg, eventually_ge_atTop 2] with x hN hF hx
  let S := (Ioc x (2 * x)).filter (fun n =>
    n ≡ γ [MOD (∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1))] ∧
    ∀ p : ℕ, p.Prime → p ∣ n.choose k → (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ ≤ p)
  let T := (x : ℝ) ^ ((100 * (k : ℝ))⁻¹)
  let D := (x : ℝ) ^ ((100 * (k : ℝ) ^ 2)⁻¹)
  let N := S.filter (fun n => ∃ p a : ℕ → ℕ,
      (∀ i < k, (p i = 1 ∨ ((p i).Prime ∧ T ≤ p i)) ∧
        (a i : ℝ) < T ^ 3 ∧ p i * a i ∣ (n - i) / g i ∧
        ((p i * a i : ℕ) : ℝ) < (x : ℝ) ^ (35 / 100 : ℝ)) ∧
      n < 2 * (∏ i ∈ range k, p i * a i) ∧ (∏ i ∈ range k, p i * a i) ≤ n ∧
      (∃ i < k, ∃ j < k, i ≠ j ∧ 1 < p i ∧ p i ≤ p j ∧ (p j : ℝ) ≤ D * p i))
  let F := S.filter (fun n => ∃ p a : ℕ → ℕ,
      (∀ i < k, (p i = 1 ∨ ((p i).Prime ∧ T ≤ p i)) ∧
        (a i : ℝ) < T ^ 3 ∧ p i * a i ∣ (n - i) / g i ∧
        ((p i * a i : ℕ) : ℝ) < (x : ℝ) ^ (35 / 100 : ℝ)) ∧
      n < 2 * (∏ i ∈ range k, p i * a i) ∧ (∏ i ∈ range k, p i * a i) ≤ n ∧
      ¬ (∃ i < k, ∃ j < k, i ≠ j ∧ 1 < p i ∧ p i ≤ p j ∧ (p j : ℝ) ≤ D * p i))
  have hkpos : 0 < k := hk
  have ht : 1 < T := Real.one_lt_rpow (by exact_mod_cast (show 1 < x by omega)) (by positivity)
  have hN' : 80 * N.card ≤ 9 * S.card := hN
  have hF' : 80 * F.card ≤ 9 * S.card := hF
  refine le_trans (Nat.mul_le_mul_left 40 (Finset.card_le_card (t := N ∪ F) ?_)) ?_
  · intro n hn'
    obtain ⟨hnS, f, hd, _, hlo, hhi, hb, hu⟩ := mem_filter.mp hn'
    have extract : ∀ i : ℕ, ∃ p a : ℕ, f i = p * a ∧
        (i < k → (p = 1 ∨ (p.Prime ∧ T ≤ p)) ∧ (a : ℝ) < T ^ 3) := by
      intro i
      by_cases hi : i < k
      · by_cases h : (f i : ℝ) < T ^ 3
        · exact ⟨1, f i, (one_mul _).symm, fun _ => ⟨Or.inl rfl, h⟩⟩
        have ht3 : T ≤ T ^ 3 := le_self_pow₀ ht.le (by decide)
        obtain ⟨d, ⟨a, he⟩, htd, hs⟩ := split T ht (f i) (ht3.trans (le_of_not_gt h))
        have ha : (a : ℝ) < T := (hu i hi d a he).resolve_left (not_lt.mpr htd)
        refine ⟨d, a, he, fun _ => ⟨Or.inr ⟨hs.resolve_left ?_, htd⟩, ha.trans_le ht3⟩⟩
        intro hsmall
        apply h
        rw [he, Nat.cast_mul, pow_succ]
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hsmall.le ha (Nat.cast_nonneg _) (pow_pos (lt_trans zero_lt_one ht) _)
      · exact ⟨1, f i, (one_mul _).symm, fun h => (hi h).elim⟩
    choose p a he hp using extract
    have eq : f = fun i => p i * a i := funext he
    subst f
    have data := fun i (hi : i < k) =>
      And.intro (hp i hi).1 (And.intro (hp i hi).2 (And.intro (hd i hi) (hb i hi)))
    by_cases hc : (∃ i < k, ∃ j < k, i ≠ j ∧ 1 < p i ∧ p i ≤ p j ∧ (p j : ℝ) ≤ D * p i)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnS, p, a, data, hlo, hhi, hc⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hnS, p, a, data, hlo, hhi, hc⟩)
  · have := Finset.card_union_le N F
    change 40 * (N ∪ F).card ≤ 9 * S.card
    omega

end OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R1_H4_R1
