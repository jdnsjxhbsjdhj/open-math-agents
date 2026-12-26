import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1

-- Credit: @bigdegenenergy

/-!
Split the super-polynomial conditioning regime into three components:
1. A baseline unit-cardinality well-conditioned witness for every n >= 2
   together with emptiness of equilibria for n = 1.
2. Geometric localization of any finite pole-free sample into a single
   site-free ball capturing a linear-in-n fraction of the points.
3. A polynomial bound on the number of ill-conditioned equilibria of an
   integral configuration inside a single site-free ball.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1

open Arxiv.«2607.27197»

private lemma raise_margin_local {n L M : ℕ} (hLM : L ≤ M)
    (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
    (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x ∈ T, ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
      (∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖ ≤ (2 : ℝ) ^ L * dist x (a j) *
        ‖fderiv ℝ (fun y => ∑ i, q i • ((‖y - a i‖ ^ 3)⁻¹ • (y - a i))) x v‖) :
    ∀ x ∈ T, ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
      (∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖ ≤ (2 : ℝ) ^ M * dist x (a j) *
        ‖fderiv ℝ (fun y => ∑ i, q i • ((‖y - a i‖ ^ 3)⁻¹ • (y - a i))) x v‖ := by
  intro x hx v j
  exact (h x hx v j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hLM)
      dist_nonneg) (norm_nonneg _))

/-- Single-charge configurations have no equilibria, and every n >= 2 admits a
configuration with a single equilibrium of conditioning threshold at most 1. -/
def H1 : Prop :=
  (∀ (q : Fin 1 → ℝ) (a : Fin 1 → EuclideanSpace ℝ (Fin 3)),
    (∀ j, q j ≠ 0) → equilibria q a = ∅) ∧
  (∀ n : ℕ, 2 ≤ n →
    ∃ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
      (T : Finset (EuclideanSpace ℝ (Fin 3))),
      Function.Injective a ∧ (∀ j, q j ≠ 0) ∧
      (∀ x ∈ T, x ∈ equilibria q a) ∧
      T.card = 1 ∧
      ∀ x ∈ T, ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
        (∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖ ≤ (2 : ℝ) ^ 1 * dist x (a j) *
          ‖fderiv ℝ (fun y => ∑ i, q i • ((‖y - a i‖ ^ 3)⁻¹ • (y - a i))) x v‖)

/-- A site-free ball centered at a sample point captures at least a 1/(K*n)
fraction of any finite nonempty set disjoint from the n charge sites. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ (n : ℕ), 2 ≤ n →
    ∀ (a : Fin n → EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3))),
      S.Finite → S.Nonempty → S ⊆ (Set.range a)ᶜ →
      ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), c ∈ S ∧ 0 < r ∧
        (∀ j, r < dist c (a j)) ∧
        S.encard ≤ (((K * n : ℕ) : ℕ∞) * (S ∩ Metric.ball c r).encard)

/-- Inside any single site-free ball, an integral configuration of n >= 2 charges
has polynomially many equilibria whose pointwise conditioning exceeds C * n^d. -/
def H3 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 2 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
      (T : Finset (EuclideanSpace ℝ (Fin 3))),
      Function.Injective a → (∀ j, q j ≠ 0) →
      (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
      (∃ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
        q = (fun j => (p j : ℝ)) ∧
        a = (fun j => WithLp.toLp 2 (fun k => (b j k : ℝ)))) →
      (∀ x ∈ T, ¬ (∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
        (∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖ ≤
          (2 : ℝ) ^ (C * n ^ d) * dist x (a j) *
            ‖fderiv ℝ (fun y => ∑ i, q i • ((‖y - a i‖ ^ 3)⁻¹ • (y - a i))) x v‖)) →
      ∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), c ∈ T → 0 < r →
        (∀ j, r < dist c (a j)) →
        ((T : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball c r).encard ≤ (C * n ^ d : ℕ)

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨hOne, hBase⟩ ⟨K, hKpos, hBall⟩ ⟨C, d, hLocal⟩
  let B : ℕ := max 2 (2 * K * C + C)
  let e : ℕ := d + 1
  refine ⟨B, e, ?_⟩
  intro n hn
  dsimp only
  intro σ L w hLeast hMax hGood hBig
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2'
  · exfalso
    have hempty : equilibria w.1 w.2.1 = ∅ := hOne w.1 w.2.1 hMax.1.2.1
    have hTempty : w.2.2 = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have heq : x ∈ equilibria w.1 w.2.1 := (hMax.1.2.2 x hx).1
      rw [hempty] at heq
      exact heq
    have hgood0 : ∀ x ∈ w.2.2, ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin 1),
        (∑ i, |w.1 i| / dist x (w.2.1 i) ^ 2) * ‖v‖ ≤
          (2 : ℝ) ^ 0 * dist x (w.2.1 j) *
            ‖fderiv ℝ (fun y => ∑ i, w.1 i • ((‖y - w.2.1 i‖ ^ 3)⁻¹ • (y - w.2.1 i))) x v‖ := by
      intro x hx
      rw [hTempty] at hx
      exact absurd hx (Finset.notMem_empty x)
    have hL0 : L ≤ 0 := hLeast.2 ⟨w, hMax, hgood0⟩
    omega
  · have hn2 : 2 ≤ n := hn2'
    have hpow_le : n ^ d ≤ n ^ e := Nat.pow_le_pow_right hn (Nat.le_succ d)
    have hpow_pos : 1 ≤ n ^ e := Nat.one_le_pow e n hn
    have hB2 : 2 ≤ B := le_max_left 2 _
    have hBC : C ≤ B := le_trans (Nat.le_add_left C (2 * K * C)) (le_max_right 2 _)
    have hB2KC : 2 * K * C ≤ B := le_trans (Nat.le_add_right (2 * K * C) C) (le_max_right 2 _)
    have hCB : C * n ^ d ≤ B * n ^ e := Nat.mul_le_mul hBC hpow_le
    have h1B : 1 ≤ B * n ^ e := by
      calc 1 ≤ 2 * 1 := by omega
        _ ≤ B * n ^ e := Nat.mul_le_mul hB2 hpow_pos
    have h2B : 2 ≤ B * n ^ e := by
      calc 2 = 2 * 1 := by omega
        _ ≤ B * n ^ e := Nat.mul_le_mul hB2 hpow_pos
    let P : EuclideanSpace ℝ (Fin 3) → Prop := fun x =>
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
        (∑ i, |w.1 i| / dist x (w.2.1 i) ^ 2) * ‖v‖ ≤
          (2 : ℝ) ^ (C * n ^ d) * dist x (w.2.1 j) *
            ‖fderiv ℝ (fun y => ∑ i, w.1 i • ((‖y - w.2.1 i‖ ^ 3)⁻¹ • (y - w.2.1 i))) x v‖
    let Tgood := w.2.2.filter P
    let Tbad := w.2.2.filter (fun x => ¬ P x)
    have hsplit : Tgood.card + Tbad.card = w.2.2.card := by
      simp only [Tgood, Tbad, Finset.card_filter, ← Finset.sum_add_distrib]
      trans ∑ _x ∈ w.2.2, 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : P x <;> simp [hx]
      · simp
    have hbad_bound : Tbad.card ≤ K * C * n ^ e := by
      by_cases hne : Tbad.Nonempty
      · have hSfin : (Tbad : Set (EuclideanSpace ℝ (Fin 3))).Finite := Tbad.finite_toSet
        have hSne : (Tbad : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := Finset.coe_nonempty.mpr hne
        have hSsub : (Tbad : Set (EuclideanSpace ℝ (Fin 3))) ⊆ (Set.range w.2.1)ᶜ := by
          intro x hx
          have hxT : x ∈ w.2.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
          exact (hMax.1.2.2 x hxT).1.1
        obtain ⟨c, r, hcS, hr, hclear, hcov⟩ := hBall n hn2 w.2.1 (Tbad : Set _) hSfin hSne hSsub
        have hcT : c ∈ Tbad := Finset.mem_coe.mp hcS
        have hTbad_nd : ∀ x ∈ Tbad, x ∈ nondegenerateEquilibria w.1 w.2.1 := fun x hx =>
          hMax.1.2.2 x (Finset.mem_filter.mp hx).1
        have hTbad_bad : ∀ x ∈ Tbad, ¬ P x := fun x hx => (Finset.mem_filter.mp hx).2
        have hloc := hLocal n hn2 w.1 w.2.1 Tbad hMax.1.1 hMax.1.2.1 hTbad_nd hMax.2.1
          hTbad_bad c r hcT hr hclear
        have htot : (Tbad.card : ℕ∞) ≤ ((K * C * n ^ e : ℕ) : ℕ∞) := by
          calc
            (Tbad.card : ℕ∞) = (Tbad : Set (EuclideanSpace ℝ (Fin 3))).encard := by
              rw [Set.encard_coe_eq_coe_finsetCard]
            _ ≤ (((K * n : ℕ) : ℕ∞) *
                  ((Tbad : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball c r).encard) := hcov
            _ ≤ (((K * n : ℕ) : ℕ∞) * ((C * n ^ d : ℕ) : ℕ∞)) := by gcongr
            _ = (((K * n) * (C * n ^ d) : ℕ) : ℕ∞) := by norm_cast
            _ = ((K * C * n ^ e : ℕ) : ℕ∞) := by
              congr 1
              simp only [e, pow_succ]
              ring
        exact_mod_cast htot
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    rcases le_or_gt Tbad.card Tgood.card with hle | hgt
    · refine ⟨(w.1, w.2.1, Tgood), hMax.1.1, hMax.1.2.1, ?_, ?_, ?_⟩
      · intro x hx
        exact (hMax.1.2.2 x (Finset.mem_filter.mp hx).1).1
      · exact raise_margin_local hCB w.1 w.2.1 Tgood (fun x hx => (Finset.mem_filter.mp hx).2)
      · calc
          w.2.2.card = Tgood.card + Tbad.card := hsplit.symm
          _ ≤ Tgood.card + Tgood.card := Nat.add_le_add_left hle _
          _ = 2 * Tgood.card := by ring
          _ ≤ (B * n ^ e) * Tgood.card := Nat.mul_le_mul_right _ h2B
    · obtain ⟨q₀, a₀, T₀, ha₀, hq₀, hT₀, hcard₀, hgood₀⟩ := hBase n hn2
      refine ⟨(q₀, a₀, T₀), ha₀, hq₀, hT₀, raise_margin_local h1B q₀ a₀ T₀ hgood₀, ?_⟩
      rw [hcard₀, mul_one]
      calc
        w.2.2.card = Tgood.card + Tbad.card := hsplit.symm
        _ ≤ Tbad.card + Tbad.card := Nat.add_le_add_right hgt.le _
        _ = 2 * Tbad.card := by ring
        _ ≤ 2 * (K * C * n ^ e) := Nat.mul_le_mul_left 2 hbad_bound
        _ = (2 * K * C) * n ^ e := by ring
        _ ≤ B * n ^ e := Nat.mul_le_mul_right _ hB2KC

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1
