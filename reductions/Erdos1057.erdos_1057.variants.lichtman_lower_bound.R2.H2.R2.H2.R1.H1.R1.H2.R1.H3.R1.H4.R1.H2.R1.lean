import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical


namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def modulus (u : Quad) : ℕ := u.1 * u.2.1 * u.2.2.1 * u.2.2.2

private noncomputable def band (y : ℝ) : Finset ℕ := Ioc ⌊y⌋₊ ⌊(9 / 8 : ℝ) * y⌋₊

private noncomputable def fullBox (R S T U : ℝ) : Finset Quad := band R ×ˢ (band S ×ˢ (band T ×ˢ band U))

private noncomputable def divisorWeight (q : ℕ) : ℝ := (q.divisors.card : ℝ) / (q.totient : ℝ)

private noncomputable def smallDivisor (L : ℝ) (q : ℕ) : ℕ :=
  (insert 1 (q.divisors.filter (· ≤ ⌊L⌋₊))).max' (by simp)

private noncomputable def projected (n q d : ℕ) : ℝ :=
  if n.Coprime q ∧ n ≡ 1 [MOD d] then (d.totient : ℝ) / (q.totient : ℝ) else 0

private noncomputable def baseline (n q : ℕ) : ℝ :=
  if n.Coprime q then 1 / (q.totient : ℝ) else 0

private noncomputable def smoothSlice (x a b α : ℝ) : Finset ℕ :=
  let z₀ := ⌊x ^ ((1 : ℝ) / log (log x) ^ 3)⌋₊
  let y₁ := ⌊x ^ ((1 : ℝ) / (4 * log (log x)))⌋₊
  (Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊).filter
    (fun n => (∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p) < y₁)

private noncomputable def fineDiscrepancy (L : ℝ) (n : ℕ) (u : Quad) : ℝ :=
  (if n ≡ 1 [MOD modulus u] then (1 : ℝ) else 0) -
    projected n (modulus u) (smallDivisor L (modulus u))

private theorem smallDivisor_spec {L : ℝ} {q : ℕ} (hL : 1 ≤ L) :
    1 ≤ smallDivisor L q ∧ (smallDivisor L q : ℝ) ≤ L ∧ smallDivisor L q ∣ q := by
  have hh := max'_mem (insert 1 (q.divisors.filter (· ≤ ⌊L⌋₊))) (by simp)
  change smallDivisor L q ∈ _ at hh
  rcases mem_insert.mp hh with he | hf
  · simp [he, hL]
  · obtain ⟨hm, hb⟩ := mem_filter.mp hf
    have hd := (Nat.mem_divisors.mp hm).1
    have hn := (Nat.mem_divisors.mp hm).2
    have hp : 0 < smallDivisor L q := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
    exact ⟨hp, (Nat.cast_le.mpr hb).trans (Nat.floor_le (by linarith)), hd⟩

private theorem residue_inverse {a d : ℕ} (ha : a.Coprime d) :
    ∃ r : ℕ, r.Coprime d ∧ ∀ b : ℕ, (a * b ≡ 1 [MOD d]) ↔ b ≡ r [MOD d] := by
  let r := ((a : ZMod d)⁻¹).val
  have hr : a * r ≡ 1 [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_mul, Nat.cast_one] using ZMod.mul_val_inv ha
  refine ⟨r, Nat.coprime_of_mul_modEq_one a (by simpa only [mul_comm] using hr), ?_⟩
  intro b
  constructor
  · intro hb
    exact (hb.trans hr.symm).cancel_left_of_coprime ha.symm
  · intro hb
    exact (hb.mul_left a).trans hr

private theorem correction_bound (J : Finset ℕ) (β : ℕ → ℝ) {a q d : ℕ} {D : ℝ}
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ∣ q) (hD : 0 ≤ D)
    (hsw : ∀ r : ℕ, r.Coprime d →
      |(∑ b ∈ J.filter (fun b => b ≡ r [MOD d] ∧ b.Coprime q), β b) -
        (1 / (d.totient : ℝ)) * (∑ b ∈ J.filter (fun b => b.Coprime (d * q)), β b)| ≤
        (q.divisors.card : ℝ) * D) :
    |∑ b ∈ J, β b * (projected (a * b) q d - baseline (a * b) q)| ≤
      (d.totient : ℝ) * divisorWeight q * D := by
  by_cases ha : a.Coprime q
  · obtain ⟨r, hr, hres⟩ := residue_inverse (ha.coprime_dvd_right hdq)
    have hcop : ∀ b : ℕ, b.Coprime (d * q) ↔ b.Coprime q := by
      intro b
      rw [Nat.coprime_mul_iff_right]
      exact ⟨And.right, fun hb => ⟨hb.coprime_dvd_right hdq, hb⟩⟩
    have hab (b : ℕ) : (a * b).Coprime q ↔ b.Coprime q :=
      Nat.coprime_mul_iff_left.trans (and_iff_right ha)
    have h₁ : (∑ b ∈ J, β b * projected (a * b) q d) =
        (d.totient : ℝ) / (q.totient : ℝ) *
          ∑ b ∈ J.filter (fun b => b ≡ r [MOD d] ∧ b.Coprime q), β b := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      have ht : ((a * b).Coprime q ∧ a * b ≡ 1 [MOD d]) ↔
          (b ≡ r [MOD d] ∧ b.Coprime q) :=
        (and_congr (hab b) (hres b)).trans and_comm
      by_cases hb : b ≡ r [MOD d] ∧ b.Coprime q
      · rw [projected, if_pos (ht.mpr hb), if_pos hb, mul_comm]
      · rw [projected, if_neg (fun hh => hb (ht.mp hh)), if_neg hb, mul_zero]
    have h₂ : (∑ b ∈ J, β b * baseline (a * b) q) =
        1 / (q.totient : ℝ) * ∑ b ∈ J.filter (fun b => b.Coprime (d * q)), β b := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      have ht := (hab b).trans (hcop b).symm
      by_cases hb : b.Coprime (d * q)
      · rw [baseline, if_pos (ht.mpr hb), if_pos hb, mul_comm]
      · rw [baseline, if_neg (fun hh => hb (ht.mp hh)), if_neg hb, mul_zero]
    have hφd : (d.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hd).ne'
    have hφq : (q.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    simp_rw [mul_sub, Finset.sum_sub_distrib, h₁, h₂]
    rw [show 1 / (q.totient : ℝ) =
        ((d.totient : ℝ) / (q.totient : ℝ)) * (1 / (d.totient : ℝ)) by
          field_simp]
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((d.totient : ℝ) / (q.totient : ℝ)) * ((q.divisors.card : ℝ) * D) :=
        mul_le_mul_of_nonneg_left (hsw r hr) (by positivity)
      _ = _ := by unfold divisorWeight; ring
  · have hnot (b : ℕ) : ¬ (a * b).Coprime q := fun hb => ha (Nat.coprime_mul_iff_left.mp hb).1
    simp only [projected, baseline, hnot, false_and, if_false,
      sub_self, mul_zero, Finset.sum_const_zero, abs_zero]
    exact mul_nonneg (by unfold divisorWeight; positivity) hD

private theorem four_le {a b c d A B C D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) (hD : d ≤ D) :
    a * b * c * d ≤ A * B * C * D :=
  mul_le_mul
    (mul_le_mul (mul_le_mul hA hB hb (ha.trans hA)) hC hc
      (mul_nonneg (ha.trans hA) (hb.trans hB))) hD hd
    (mul_nonneg (mul_nonneg (ha.trans hA) (hb.trans hB)) (hc.trans hC))

private theorem band_bounds {y : ℝ} (hy : 1 ≤ y) {n : ℕ} (hn : n ∈ band y) :
    y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 9 / 8 * y := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  exact ⟨((Nat.floor_lt (by linarith)).mp hl).le,
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩

private theorem box_modulus_bounds {R S T U x : ℝ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hT : 1 ≤ T) (hU : 1 ≤ U) (hprod : R * S * T * U ≤ x)
    {u : Quad} (hu : u ∈ fullBox R S T U) : 1 ≤ modulus u ∧ (modulus u : ℝ) ≤ 2 * x := by
  simp only [fullBox, Finset.mem_product] at hu
  obtain ⟨hr, hs, ht, hm⟩ := hu
  have hr' := band_bounds hR hr
  have hs' := band_bounds hS hs
  have ht' := band_bounds hT ht
  have hm' := band_bounds hU hm
  have hlow := four_le (by linarith : 0 ≤ R) (by linarith : 0 ≤ S)
    (by linarith : 0 ≤ T) (by linarith : 0 ≤ U) hr'.1 hs'.1 ht'.1 hm'.1
  have hhi := four_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hr'.2 hs'.2 ht'.2 hm'.2
  have h1 : 1 ≤ R * S * T * U := by
    simpa using four_le (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) (by norm_num) (by norm_num)
      hR hS hT hU
  constructor
  · exact_mod_cast (show (1 : ℝ) ≤ (modulus u : ℝ) by simpa only [modulus, Nat.cast_mul] using h1.trans hlow)
  · push_cast [modulus]
    calc
      _ ≤ (9 / 8 * R) * (9 / 8 * S) * (9 / 8 * T) * (9 / 8 * U) := hhi
      _ = (9 / 8 : ℝ) ^ 4 * (R * S * T * U) := by ring
      _ ≤ 2 * x := by nlinarith only [h1, hprod]

private theorem filtered_band_subset {a b y : ℝ} (ha : 1 ≤ a) (hb : b ≤ 9 / 8)
    (hy : 0 ≤ y) (g : ℕ → Prop) [DecidablePred g] :
    (Ioc ⌊a * y⌋₊ ⌊b * y⌋₊).filter g ⊆ band y := by
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.floor_mono (le_mul_of_one_le_left hy ha)) hl,
    hu.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hb hy))⟩

private theorem divisorWeight_nonneg (q : ℕ) : 0 ≤ divisorWeight q := by
  unfold divisorWeight
  positivity

private theorem weighted_error_bound (Q : Finset Quad) (E : ℕ → Quad → ℝ)
    (M M' N N' : ℕ) (α β : ℕ → ℝ) {L D V : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hα : ∀ a ∈ Ioc M M', |α a| ≤ 1)
    (hmass : ∑ u ∈ Q, divisorWeight (modulus u) ≤ V)
    (hrow : ∀ u ∈ Q, ∀ a : ℕ, |∑ b ∈ Ioc N N', β b * E (a * b) u| ≤
      L * divisorWeight (modulus u) * D) :
    |∑ u ∈ Q, ∑ a ∈ Ioc M M', α a * ∑ b ∈ Ioc N N', β b * E (a * b) u| ≤
      ((M' : ℝ) * L * D) * V := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ Q, ((M' : ℝ) * L * D) * divisorWeight (modulus u) := by
      refine sum_le_sum fun u hu => (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ Ioc M M', L * divisorWeight (modulus u) * D := by
          refine sum_le_sum fun a ha => ?_
          rw [abs_mul]
          simpa only [one_mul] using mul_le_mul (hα a ha) (hrow u hu a) (abs_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          have hc : ((Ioc M M').card : ℝ) ≤ (M' : ℝ) := by
            rw [Nat.card_Ioc]
            exact_mod_cast Nat.sub_le M' M
          calc
            _ ≤ (M' : ℝ) * (L * divisorWeight (modulus u) * D) :=
              mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hL (divisorWeight_nonneg _)) hD)
            _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hmass (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL) hD)

private theorem log_error_budget {x : ℝ} (hx : 1 ≤ x) (hxlog : 2 ≤ log x)
    {A B A' M' N' : ℕ} (hA' : A + 1 + B + 20 ≤ A')
    (hprodhi : ((M' * N' : ℕ) : ℝ) ≤ 2 * x) :
    ((M' : ℝ) * log x ^ B * ((N' : ℝ) / log x ^ A')) * log x ^ (16 : ℕ) ≤
      x / log x ^ (A + 1) := by
  have hlog1 : 1 ≤ log x := by linarith
  have hlogpos : 0 < log x := by linarith
  have hnum : (M' : ℝ) * (N' : ℝ) ≤ 2 * x := by exact_mod_cast hprodhi
  have hfour : log x ^ (A + 1 + B + 16 + 1) ≤ log x ^ A' :=
    pow_le_pow_right₀ hlog1 (by omega)
  have hstrong : 2 * (log x ^ (A + 1) * log x ^ B * log x ^ (16 : ℕ)) ≤ log x ^ A' := by
    refine (mul_le_mul_of_nonneg_right hxlog (by positivity)).trans ?_
    simpa only [pow_add, pow_one, mul_comm (log x)] using hfour
  rw [show (M' : ℝ) * log x ^ B * (↑N' / log x ^ A') * log x ^ (16 : ℕ) =
    ((M' : ℝ) * (N' : ℝ) * (log x ^ B * log x ^ (16 : ℕ))) / log x ^ A' by ring]
  apply (div_le_div_iff₀ (pow_pos hlogpos _) (pow_pos hlogpos _)).mpr
  calc
    _ ≤ (2 * x) * (log x ^ B * log x ^ (16 : ℕ)) * log x ^ (A + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity)) (by positivity)
    _ = x * (2 * (log x ^ (A + 1) * log x ^ B * log x ^ (16 : ℕ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hstrong (by positivity)
-- An elementary moment controls the accumulated small-progression errors.
def H1 : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ R S T U : ℝ, 1 ≤ R → 1 ≤ S → 1 ≤ T → 1 ≤ U → R * S * T * U ≤ x →
    let J (Y : ℝ) := Ioc ⌊Y⌋₊ ⌊(9 / 8 : ℝ) * Y⌋₊
    (∑ u ∈ J R ×ˢ (J S ×ˢ (J T ×ˢ J U)),
      let q := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
      (q.divisors.card : ℝ) / (q.totient : ℝ)) ≤ log x ^ (16 : ℕ)

-- The remaining estimate uses the conditional mean on a small divisor of each modulus.
def H2 : Prop :=
  ∀ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ,
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 →
    ∀ (rough : Bool) (A : ℕ), ∃ B A' : ℕ, A + B + 20 ≤ A' ∧ ∀ᶠ x : ℝ in atTop,
      let I := smoothSlice x
      let Im0 := I m₁ m₂ (293 / 625)
      let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
      let box := I r₁ r₂ (1249 / 40000) ×ˢ (I s₁ s₂ (1247 / 80000) ×ˢ (I t₁ t₂ (1247 / 80000) ×ˢ Im))
      let Δ := fineDiscrepancy (log x ^ B)
      ∀ (M M' N N' : ℕ) (α β : ℕ → ℝ),
        x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
        x ^ (293 / 625 + 1 / 100000 : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ x ^ ((1 : ℝ) / 2) →
        N ≤ N' → N' ≤ 2 * N → x / log x ^ (A + 20) < ((M' * N' : ℕ) : ℝ) → ((M' * N' : ℕ) : ℝ) ≤ 2 * x →
        (∀ a ∈ Ioc M M', |α a| ≤ 1) → (∀ b ∈ Ioc N N', |β b| ≤ 1) →
        (∀ d r k : ℕ, 1 ≤ d → (d : ℝ) ≤ log x ^ B → Nat.Coprime r d → 1 ≤ k → (k : ℝ) ≤ 2 * x →
          |(∑ b ∈ (Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
            ((1 : ℝ) / (Nat.totient d : ℝ)) *
              (∑ b ∈ (Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
            (k.divisors.card : ℝ) * (N' : ℝ) / log x ^ A') →
        |∑ u ∈ box, ∑ a ∈ Ioc M M', α a * ∑ b ∈ Ioc N N', β b * Δ (a * b) u| ≤ x / log x ^ A

section

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2
  intro r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂ ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough A
  obtain ⟨B, A', hA', h2⟩ :=
    h2 r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂ ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough (A + 1)
  refine ⟨B, A', ?_⟩
  have hlog : ∀ᶠ x : ℝ in atTop, 2 ≤ log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  filter_upwards [h1, h2, hlog, eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hxlog hx
  let z₀ := ⌊x ^ ((1 : ℝ) / log (log x) ^ 3)⌋₊
  let y₁ := ⌊x ^ ((1 : ℝ) / (4 * log (log x)))⌋₊
  let g (n : ℕ) := (∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p) < y₁
  let I (a b α : ℝ) := (Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊).filter g
  let Im0 := I m₁ m₂ (293 / 625)
  let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
  let box := I r₁ r₂ (1249 / 40000) ×ˢ (I s₁ s₂ (1247 / 80000) ×ˢ (I t₁ t₂ (1247 / 80000) ×ˢ Im))
  let fine (n : ℕ) (u : Quad) := (if n ≡ 1 [MOD modulus u] then (1 : ℝ) else 0) -
    projected n (modulus u) (smallDivisor (log x ^ B) (modulus u))
  let err (n : ℕ) (u : Quad) :=
    projected n (modulus u) (smallDivisor (log x ^ B) (modulus u)) - baseline n (modulus u)
  have hdecomp (n : ℕ) (u : Quad) :
      (if n ≡ 1 [MOD modulus u] then (1 : ℝ) else 0) - baseline n (modulus u) =
        fine n u + err n u := by dsimp [fine, err]; ring
  let R := x ^ (1249 / 40000 : ℝ)
  let S := x ^ (1247 / 80000 : ℝ)
  let U := x ^ (293 / 625 : ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow hx (by norm_num)
  have hS : 1 ≤ S := Real.one_le_rpow hx (by norm_num)
  have hU : 1 ≤ U := Real.one_le_rpow hx (by norm_num)
  have hproduct : R * S * S * U ≤ x := by
    dsimp [R, S, U]
    rw [← Real.rpow_add (by linarith : 0 < x), ← Real.rpow_add (by linarith : 0 < x),
      ← Real.rpow_add (by linarith : 0 < x)]
    apply (Real.rpow_le_rpow_of_exponent_le hx (show _ ≤ (1 : ℝ) by norm_num)).trans_eq
    exact Real.rpow_one x
  have hsub : box ⊆ fullBox R S S U := by
    have hIm : Im ⊆ band U := by
      have hIm0 : Im0 ⊆ band U := filtered_band_subset (y := U) hm₁ hm₂ (zero_le_one.trans hU) g
      dsimp [Im]
      split_ifs
      · exact (filter_subset _ _).trans hIm0
      · exact hIm0
    exact product_subset_product (filtered_band_subset (y := R) hr₁ hr₂ (zero_le_one.trans hR) g)
      (product_subset_product (filtered_band_subset (y := S) hs₁ hs₂ (zero_le_one.trans hS) g)
        (product_subset_product (filtered_band_subset (y := S) ht₁ ht₂ (zero_le_one.trans hS) g) hIm))
  have hmass : ∑ u ∈ box, divisorWeight (modulus u) ≤ log x ^ (16 : ℕ) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => divisorWeight_nonneg _)).trans
      (hx1 R S S U hR hS hS hU hproduct)
  have hlog1 : 1 ≤ log x := by linarith
  have hlogpos : 0 < log x := by linarith
  dsimp only
  intro M M' N N' α β hM hMM' hM'2M hN hNhalf hNN' hN'2N hprodlo hprodhi hα hβ hsw
  let bal (F : ℕ → Quad → ℝ) := ∑ u ∈ box, ∑ a ∈ Ioc M M', α a * ∑ b ∈ Ioc N N', β b * F (a * b) u
  change |bal (fun n u => (if n ≡ 1 [MOD modulus u] then (1 : ℝ) else 0) - baseline n (modulus u))| ≤ _
  simp_rw [hdecomp]
  have heq : bal (fun n u => fine n u + err n u) = bal fine + bal err := by
    simp only [bal, mul_add, sum_add_distrib]
  have hlow' : x / log x ^ (A + 1 + 20) < ((M' * N' : ℕ) : ℝ) := by
    refine lt_of_le_of_lt ?_ hprodlo
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hlogpos _)
      (pow_le_pow_right₀ hlog1 (by omega))
  have hfine : |bal fine| ≤ x / log x ^ (A + 1) :=
    hx2 M M' N N' α β hM hMM' hM'2M hN hNhalf hNN' hN'2N hlow' hprodhi hα hβ hsw
  let D : ℝ := (N' : ℝ) / log x ^ A'
  have hD : 0 ≤ D := by positivity
  have hrow : ∀ u ∈ box, ∀ a : ℕ,
      |∑ b ∈ Ioc N N', β b * err (a * b) u| ≤
        log x ^ B * divisorWeight (modulus u) * D := by
    intro u hu a
    obtain ⟨hq, hqx⟩ := box_modulus_bounds hR hS hS hU hproduct (hsub hu)
    let q := modulus u
    let d := smallDivisor (log x ^ B) q
    obtain ⟨hd, hdL, hdq⟩ := smallDivisor_spec (L := log x ^ B) (q := q) (one_le_pow₀ hlog1)
    have hh := correction_bound (Ioc N N') β (a := a) hq hd hdq hD (by
      intro r hr
      simpa only [D, mul_div_assoc] using hsw d r q hd hdL hr hq hqx)
    refine hh.trans ?_
    have hφ : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hφ.trans hdL)
      (divisorWeight_nonneg _)) hD
  have herr : |bal err| ≤ ((M' : ℝ) * log x ^ B * D) * log x ^ (16 : ℕ) :=
    weighted_error_bound box err M M' N N' α β (pow_nonneg hlogpos.le _) hD hα hmass hrow
  have hsmall : |bal err| ≤ x / log x ^ (A + 1) :=
    herr.trans (log_error_budget hx hxlog hA' hprodhi)
  rw [heq]
  calc
    _ ≤ |bal fine| + |bal err| := abs_add_le _ _
    _ ≤ x / log x ^ (A + 1) + x / log x ^ (A + 1) := add_le_add hfine hsmall
    _ = (x / log x ^ A) * (2 / log x) := by rw [pow_succ]; ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ((div_le_one hlogpos).mpr hxlog)
        (show 0 ≤ x / log x ^ A by positivity)

end

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
