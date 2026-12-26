import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of Banks-Freiberg-Maynard Theorem 4.3(i) (two occupied sieve blocks
out of nine) into three standard, independent components following Section 4 of
Banks, Freiberg, and Maynard (arXiv:1404.5094):

* `H1`: Maynard-Tao / BFM smooth variational integral inequality for a symmetric
  simplex-supported test function `F` on `Fin (9 * (K' + 1)) -> Real`.
* `H2`: Modified Bombieri-Vinogradov theorem for `W`-multiples saving `1 / phi(W)`,
  avoiding at most one exceptional Siegel-zero prime `Z >= c * log (log N)`
  (BFM Lemma 4.1 and Theorem 4.2).
* `H3`: Conditional multidimensional Maynard-Tao sieve asymptotics for each shift
  `a` and 1D Selberg upper bound for each same-block prime pair `(a, b)`.

`main` proves the Chinese Remainder Theorem gluing over small primes, sums the
per-shift lower bounds and per-pair upper bounds over all 9 blocks, applies the
block occupancy inequality `c - c * (c - 1) / 2 <= 1_{c > 0}`, and extracts
`n in (N, 2N]` meeting all congruence conditions with primes in two distinct blocks.
-/

open Filter Real Finset MeasureTheory
open scoped Topology BigOperators

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1

/-- Hypothesis 1: Maynard-Tao / BFM smooth variational integral inequality for 9 blocks. -/
def H1 : Prop :=
  ∃ (K' : ℕ) (θ : ℝ) (F : (Fin (9 * (K' + 1)) → ℝ) → ℝ),
    let μ := volume.restrict (Set.Ici (0 : ℝ))
    let I := ∫ t : Fin (9 * (K' + 1)) → ℝ, (F t) ^ 2 ∂(Measure.pi fun _ => μ)
    let J := ∫ t : Fin (9 * K' + 8) → ℝ, (∫ s, F (Fin.cons s t) ∂μ) ^ 2 ∂(Measure.pi fun _ => μ)
    let K := ∫ t : Fin (9 * K' + 7) → ℝ,
      (∫ s₁, (∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ) ∂μ) ^ 2 ∂(Measure.pi fun _ => μ)
    0 < θ ∧ θ < 1 / 4 ∧ ContDiff ℝ (⊤ : ℕ∞) F ∧ (∀ t, 0 ≤ F t) ∧
    (∀ σ : Equiv.Perm (Fin (9 * (K' + 1))), ∀ t, F (t ∘ σ) = F t) ∧
    (∀ t, (∀ i, 0 ≤ t i) → 1 ≤ ∑ i, t i → F t = 0) ∧ 0 < I ∧
    1 < θ * ((9 * (K' + 1) : ℝ) * J / I) -
      ((9 * ((K' + 1) * K' / 2) : ℕ) : ℝ) * (θ ^ 2 / (1 / 4 - θ)) * (K / I)

/-- Hypothesis 2: Modified Bombieri-Vinogradov for `W`-multiples avoiding at most one
exceptional prime `Z` (BFM Theorem 4.2). -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop,
      ∃ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log N) ≤ Z)) ∧
        ∀ W : ℕ, 1 ≤ W → (W : ℝ) ≤ (N : ℝ) ^ ε₀ → Nat.Coprime W Z →
          ∀ h ≤ N, ∀ a : ℕ → ℕ, (∀ d, 1 ≤ d → Nat.Coprime (a d) (W * d)) →
            ∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊).filter (Nat.Coprime · (W * Z)),
              |(((Ioc (N + h) (2 * N + h)).filter (fun p => p.Prime ∧ Nat.ModEq (W * d) p (a d))).card : ℝ) -
                (((Ioc (N + h) (2 * N + h)).filter Nat.Prime).card : ℝ) / (W * d).totient| ≤
              N / (W.totient * (log N) ^ A)

/-- Hypothesis 3: Conditional multidimensional Maynard-Tao sieve with per-shift lower bound
and 1D Selberg upper bound on same-block prime pairs. -/
def H3 : Prop :=
  ∀ (K' : ℕ) (θ : ℝ) (F : (Fin (9 * (K' + 1)) → ℝ) → ℝ),
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let I := ∫ t : Fin (9 * (K' + 1)) → ℝ, (F t) ^ 2 ∂(Measure.pi fun _ => μ)
  let J := ∫ t : Fin (9 * K' + 8) → ℝ, (∫ s, F (Fin.cons s t) ∂μ) ^ 2 ∂(Measure.pi fun _ => μ)
  let K := ∫ t : Fin (9 * K' + 7) → ℝ,
    (∫ s₁, (∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ) ∂μ) ^ 2 ∂(Measure.pi fun _ => μ)
  0 < θ → θ < 1 / 4 → ContDiff ℝ (⊤ : ℕ∞) F → (∀ t, 0 ≤ F t) →
  (∀ σ : Equiv.Perm (Fin (9 * (K' + 1))), ∀ t, F (t ∘ σ) = F t) →
  (∀ t, (∀ i, 0 ≤ t i) → 1 ≤ ∑ i, t i → F t = 0) → 0 < I →
  ∀ c η : ℝ, 0 < c → 0 < η → ∃ δ A : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < A ∧
  ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
  ∀ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log N) ≤ Z)) →
  (∀ W : ℕ, 1 ≤ W → (W : ℝ) ≤ (N : ℝ) ^ ε₀ → Nat.Coprime W Z →
    ∀ h ≤ N, ∀ a : ℕ → ℕ, (∀ d, 1 ≤ d → Nat.Coprime (a d) (W * d)) →
      ∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊).filter (Nat.Coprime · (W * Z)),
        |(((Ioc (N + h) (2 * N + h)).filter (fun p => p.Prime ∧ Nat.ModEq (W * d) p (a d))).card : ℝ) -
          (((Ioc (N + h) (2 * N + h)).filter Nat.Prime).card : ℝ) / (W * d).totient| ≤
        N / (W.totient * (log N) ^ A)) →
  let W := ∏ p ∈ (Iic ⌊ε * log N⌋₊).filter (fun p => p.Prime ∧ p ≠ Z), p
  ∀ h : Fin 9 × Fin (K' + 1) → ℕ, Function.Injective h → (∀ a, h a ≤ N) →
  (∀ p : ℕ, p.Prime → ∃ v, ∀ a, ¬ Nat.ModEq p (h a) v) →
  (∀ a b, h a < h b → ∀ p : ℕ, p.Prime → p ∣ h b - h a → (p : ℝ) ≤ ε * log N) →
  ∀ v₀, (∀ a, Nat.Coprime (v₀ + h a) W) →
  ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
  let S := (Ioc N (2 * N)).filter (Nat.ModEq W · v₀)
  0 < ∑ n ∈ S, w n ∧
  (∀ a, (θ * (J / I) - η) * (∑ n ∈ S, w n) ≤ ∑ n ∈ S, if (n + h a).Prime then w n else 0) ∧
  (∀ a b, a.1 = b.1 → a.2 < b.2 →
    (∑ n ∈ S, if (n + h a).Prime ∧ (n + h b).Prime then w n else 0) ≤
      (θ ^ 2 / (1 / 4 - θ) * (K / I) + η) * (∑ n ∈ S, w n))

section Helpers

private lemma crt_primes (S : Finset ℕ) (hP : ∀ p ∈ S, p.Prime) (r : ℕ → ℕ) :
    ∃ v₀ : ℕ, ∀ p ∈ S, Nat.ModEq p v₀ (r p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp ih =>
    have hPs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hp_prime : p.Prime := hP p (Finset.mem_insert_self p s)
    obtain ⟨v₁, hv₁⟩ := ih hPs
    set M := ∏ q ∈ s, q
    have hcop : Nat.Coprime p M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime := hPs q hq
      have hne : p ≠ q := fun heq => hp (heq ▸ hq)
      exact hp_prime.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hd)
    let cr := Nat.chineseRemainder hcop (r p) v₁
    refine ⟨cr.val, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact cr.property.1
    · have hdvd : q ∣ M := Finset.dvd_prod_of_mem _ hqs
      exact (cr.property.2.of_dvd hdvd).trans (hv₁ q hqs)

private lemma block_indicator_le (c : ℕ) :
    (c : ℝ) - ((c * (c - 1) / 2 : ℕ) : ℝ) ≤ if 0 < c then (1 : ℝ) else 0 := by
  match c with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    simp only [Nat.succ_pos, ↓reduceIte]
    have hle : k + 1 ≤ (k + 2) * (k + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      nlinarith
    have hleR : ((k + 1 : ℕ) : ℝ) ≤ (((k + 2) * (k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hleR ⊢
    linarith

private lemma sum_pairs_eq_choose {K : ℕ} (P : Fin K → Prop) [DecidablePred P] :
    (∑ u : Fin K, ∑ v ∈ Finset.univ.filter (fun v : Fin K => u < v),
      if P u ∧ P v then (1 : ℝ) else 0) =
    (((Finset.univ.filter P).card * ((Finset.univ.filter P).card - 1) / 2 : ℕ) : ℝ) := by
  set T := Finset.univ.filter P
  have hnat :
      (∑ u : Fin K, ∑ v ∈ Finset.univ.filter (fun v : Fin K => u < v),
        if P u ∧ P v then (1 : ℕ) else 0) =
      T.card * (T.card - 1) / 2 := by
    have h1 :
        (∑ u : Fin K, ∑ v ∈ Finset.univ.filter (fun v : Fin K => u < v),
          if P u ∧ P v then (1 : ℕ) else 0) =
        ∑ u ∈ T, ∑ v ∈ T, if u < v then (1 : ℕ) else 0 := by
      calc
        (∑ u : Fin K, ∑ v ∈ Finset.univ.filter (fun v : Fin K => u < v),
            if P u ∧ P v then (1 : ℕ) else 0)
          = ∑ u : Fin K, ∑ v : Fin K, if u < v then (if P u ∧ P v then (1 : ℕ) else 0) else 0 := by
              congr 1; ext u; rw [Finset.sum_filter]
        _ = ∑ u : Fin K, if P u then (∑ v : Fin K, if P v then (if u < v then (1 : ℕ) else 0) else 0) else 0 := by
              congr 1; ext u
              by_cases hu : P u
              · simp only [hu, true_and, ↓reduceIte]
                congr 1; ext v
                by_cases hlt : u < v <;> by_cases hv : P v <;> simp [hlt, hv]
              · simp [hu]
        _ = ∑ u ∈ T, ∑ v ∈ T, if u < v then (1 : ℕ) else 0 := by
              simp only [T, Finset.sum_filter]
    rw [h1]
    set S := ∑ u ∈ T, ∑ v ∈ T, if u < v then (1 : ℕ) else 0
    have hswap : (∑ u ∈ T, ∑ v ∈ T, if v < u then (1 : ℕ) else 0) = S := by
      rw [Finset.sum_comm]
    have hadd : S + S = T.card * (T.card - 1) := by
      calc
        S + S = (∑ u ∈ T, ∑ v ∈ T, if u < v then (1 : ℕ) else 0) +
                (∑ u ∈ T, ∑ v ∈ T, if v < u then (1 : ℕ) else 0) := by rw [hswap]
        _ = ∑ u ∈ T, ∑ v ∈ T, ((if u < v then (1 : ℕ) else 0) + (if v < u then (1 : ℕ) else 0)) := by
              rw [← Finset.sum_add_distrib]
              congr 1; ext u; rw [← Finset.sum_add_distrib]
        _ = ∑ u ∈ T, ∑ v ∈ T, if u ≠ v then (1 : ℕ) else 0 := by
              congr 1; ext u; congr 1; ext v
              rcases lt_trichotomy u v with hlt | rfl | hgt
              · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
              · simp
              · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
        _ = ∑ u ∈ T, (T.erase u).card := by
              congr 1; ext u
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1
              ext v
              simp [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]
        _ = ∑ u ∈ T, (T.card - 1) := by
              refine Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
        _ = T.card * (T.card - 1) := by simp
    omega
  rw [← hnat]
  push_cast
  rfl

private lemma card_lt_pairs (K : ℕ) :
    (∑ u : Fin K, (Finset.univ.filter (fun v : Fin K => u < v)).card) = K * (K - 1) / 2 := by
  have h := sum_pairs_eq_choose (K := K) (fun _ : Fin K => True)
  have hL : (∑ u : Fin K, ∑ v ∈ Finset.univ.filter (fun v : Fin K => u < v),
      if True ∧ True then (1 : ℝ) else 0) =
      ((∑ u : Fin K, (Finset.univ.filter (fun v : Fin K => u < v)).card : ℕ) : ℝ) := by
    simp
  have hR : ((Finset.univ.filter (fun _ : Fin K => True)).card : ℕ) = K := by simp
  rw [hL, hR] at h
  exact_mod_cast h

private lemma mem_smallFinset_iff {ε : ℝ} {N Z p : ℕ} (hε : 0 < ε) (hN : 1 ≤ N) :
    p ∈ (Iic ⌊ε * log (N : ℝ)⌋₊).filter (fun p => p.Prime ∧ p ≠ Z) ↔
      p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ ε * log (N : ℝ) := by
  have hlog : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hnn : 0 ≤ ε * log (N : ℝ) := mul_nonneg hε.le hlog
  simp only [Finset.mem_filter, Finset.mem_Iic, Nat.le_floor_iff hnn]
  tauto

end Helpers

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2.H1 := by
  classical
  rintro ⟨K', θ, F, hθ_pos, hθ_lt, hF_smooth, hF_nn, hF_symm, hF_supp, hI_pos, hmargin⟩
  rintro ⟨c, hc_pos, hBV⟩
  intro hSieve
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let I := ∫ t : Fin (9 * (K' + 1)) → ℝ, (F t) ^ 2 ∂(Measure.pi fun _ => μ)
  let J := ∫ t : Fin (9 * K' + 8) → ℝ, (∫ s, F (Fin.cons s t) ∂μ) ^ 2 ∂(Measure.pi fun _ => μ)
  let K := ∫ t : Fin (9 * K' + 7) → ℝ,
    (∫ s₁, (∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ) ∂μ) ^ 2 ∂(Measure.pi fun _ => μ)
  let n1 : ℕ := 9 * (K' + 1)
  let n2 : ℕ := 9 * ((K' + 1) * K' / 2)
  let M₁ : ℝ := θ * ((9 * (K' + 1) : ℝ) * J / I)
  let M₂ : ℝ := (n2 : ℝ) * (θ ^ 2 / (1 / 4 - θ)) * (K / I)
  let δgap : ℝ := M₁ - M₂ - 1
  have hδgap_pos : 0 < δgap := by dsimp [δgap, M₁, M₂, n2, I, J, K, μ]; linarith
  let denom : ℝ := (n1 : ℝ) + (n2 : ℝ) + 1
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let η : ℝ := δgap / (2 * denom)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, A, hδ_pos, hδ_lt, hA_pos, hSieve_ε₀⟩ :=
    hSieve K' θ F hθ_pos hθ_lt hF_smooth hF_nn hF_symm hF_supp hI_pos c η hc_pos hη_pos
  obtain ⟨ε₀, hε₀_pos, hBV_A⟩ := hBV δ hδ_pos hδ_lt
  obtain ⟨ε, hε_pos, hε_le, hSieve_ev⟩ := hSieve_ε₀ ε₀ hε₀_pos
  refine ⟨K' + 1, Nat.succ_pos K', ε, c, hε_pos, hε_le, hc_pos, ?_⟩
  filter_upwards [hBV_A A hA_pos, hSieve_ev, eventually_ge_atTop 1] with N hZ_bv hSieve_N hN1
  obtain ⟨Z, hZ_cond, hZ_bound⟩ := hZ_bv
  refine ⟨Z, hZ_cond, ?_⟩
  dsimp only
  intro h hinj hle hadm hsmooth r hsafe
  set S_sm := (Iic ⌊ε * log (N : ℝ)⌋₊).filter (fun p => p.Prime ∧ p ≠ Z)
  set W := ∏ p ∈ S_sm, p
  have hS_prime : ∀ p ∈ S_sm, p.Prime := fun p hp => ((mem_smallFinset_iff hε_pos hN1).mp hp).1
  obtain ⟨v₀, hv₀⟩ := crt_primes S_sm hS_prime r
  have hcop_v₀ : ∀ a, Nat.Coprime (v₀ + h a) W := by
    intro a
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp_small : p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ ε * log (N : ℝ) :=
      (mem_smallFinset_iff hε_pos hN1).mp hp
    have hnot : ¬ p ∣ r p + h a := hsafe a p hp_small
    have hmod : Nat.ModEq p (v₀ + h a) (r p + h a) := (hv₀ p hp).add_right (h a)
    have hnot' : ¬ p ∣ v₀ + h a := fun hd => hnot ((hmod.dvd_iff (dvd_refl p)).mp hd)
    exact (hp_small.1.coprime_iff_not_dvd.mpr hnot').symm
  obtain ⟨w, hw_nn, hw_pos, hS₁_each, hS₂_each⟩ :=
    hSieve_N Z hZ_cond hZ_bound h hinj hle hadm hsmooth v₀ hcop_v₀
  set S_N := (Ioc N (2 * N)).filter (Nat.ModEq W · v₀)
  set Wtot : ℝ := ∑ n ∈ S_N, w n
  have hS₁_lb : (M₁ - (n1 : ℝ) * η) * Wtot ≤
      ∑ n ∈ S_N, w n * (∑ a : Fin 9 × Fin (K' + 1), if (n + h a).Prime then (1 : ℝ) else 0) := by
    have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin 9 × Fin (K' + 1))))
      fun a _ => hS₁_each a
    have hL : (∑ _a : Fin 9 × Fin (K' + 1), (θ * (J / I) - η) * Wtot) =
        (M₁ - (n1 : ℝ) * η) * Wtot := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, M₁, n1]
      push_cast
      ring
    have hR : (∑ a : Fin 9 × Fin (K' + 1), ∑ n ∈ S_N, if (n + h a).Prime then w n else 0) =
        ∑ n ∈ S_N, w n * (∑ a : Fin 9 × Fin (K' + 1), if (n + h a).Prime then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      congr 1; ext n
      rw [Finset.mul_sum]
      congr 1; ext a
      split_ifs <;> ring
    dsimp only [I, J, μ] at hL
    rw [hL, hR] at hsum
    exact hsum
  have hS₂_ub :
      (∑ n ∈ S_N, w n * (∑ i : Fin 9, ∑ u : Fin (K' + 1),
        ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
          if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then (1 : ℝ) else 0)) ≤
      (M₂ + (n2 : ℝ) * η) * Wtot := by
    have hsum :
        (∑ i : Fin 9, ∑ u : Fin (K' + 1), ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
          ∑ n ∈ S_N, if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then w n else 0) ≤
        ∑ _i : Fin 9, ∑ u : Fin (K' + 1), ∑ _v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
          (θ ^ 2 / (1 / 4 - θ) * (K / I) + η) * Wtot := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
      simpa only [I, K, μ] using hS₂_each (i, u) (i, v) rfl (Finset.mem_filter.mp hv).2
    have hL :
        (∑ i : Fin 9, ∑ u : Fin (K' + 1), ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
          ∑ n ∈ S_N, if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then w n else 0) =
        ∑ n ∈ S_N, w n * (∑ i : Fin 9, ∑ u : Fin (K' + 1),
          ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
            if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then (1 : ℝ) else 0) := by
      have step1 :
          (∑ i : Fin 9, ∑ u : Fin (K' + 1), ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
            ∑ n ∈ S_N, if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then w n else 0) =
          ∑ i : Fin 9, ∑ u : Fin (K' + 1), ∑ n ∈ S_N,
            ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
              if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then w n else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
      have step2 :
          (∑ i : Fin 9, ∑ u : Fin (K' + 1), ∑ n ∈ S_N,
            ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
              if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then w n else 0) =
          ∑ i : Fin 9, ∑ n ∈ S_N, ∑ u : Fin (K' + 1),
            ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
              if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then w n else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      have step3 :
          (∑ i : Fin 9, ∑ n ∈ S_N, ∑ u : Fin (K' + 1),
            ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
              if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then w n else 0) =
          ∑ n ∈ S_N, ∑ i : Fin 9, ∑ u : Fin (K' + 1),
            ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
              if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then w n else 0 :=
        Finset.sum_comm
      rw [step1, step2, step3]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hR :
        (∑ _i : Fin 9, ∑ u : Fin (K' + 1), ∑ _v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
          (θ ^ 2 / (1 / 4 - θ) * (K / I) + η) * Wtot) =
        (M₂ + (n2 : ℝ) * η) * Wtot := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Finset.card_univ, Fintype.card_fin]
      have hcard := card_lt_pairs (K' + 1)
      have hcardR : (∑ u : Fin (K' + 1), ((univ.filter (fun v : Fin (K' + 1) => u < v)).card : ℝ)) =
          (((K' + 1) * K' / 2 : ℕ) : ℝ) := by
        simpa only [Nat.cast_sum, Nat.add_sub_cancel] using congrArg (Nat.cast (R := ℝ)) hcard
      rw [hcardR]
      dsimp only [M₂, n2]
      rw [Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hL, hR] at hsum
    exact hsum
  let cblk : ℕ → Fin 9 → ℕ := fun n i =>
    (univ.filter (fun u : Fin (K' + 1) => (n + h (i, u)).Prime)).card
  let score : ℕ → ℝ := fun n =>
    (∑ a : Fin 9 × Fin (K' + 1), if (n + h a).Prime then (1 : ℝ) else 0) -
    (∑ i : Fin 9, ∑ u : Fin (K' + 1),
      ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
        if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then (1 : ℝ) else 0) - 1
  have hsum_pos : 0 < ∑ n ∈ S_N, w n * score n := by
    have hdecomp :
        (∑ n ∈ S_N, w n * score n) =
        (∑ n ∈ S_N, w n * (∑ a : Fin 9 × Fin (K' + 1), if (n + h a).Prime then (1 : ℝ) else 0)) -
        (∑ n ∈ S_N, w n * (∑ i : Fin 9, ∑ u : Fin (K' + 1),
          ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
            if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then (1 : ℝ) else 0)) -
        Wtot := by
      simp only [score, mul_sub, mul_one, Finset.sum_sub_distrib, Wtot]
    rw [hdecomp]
    have hmargin_net : 0 < (M₁ - (n1 : ℝ) * η) - (M₂ + (n2 : ℝ) * η) - 1 := by
      have h1 : ((n1 : ℝ) + (n2 : ℝ)) * η < δgap / 2 := by
        dsimp only [η]
        have hlt : (n1 : ℝ) + (n2 : ℝ) < denom := by dsimp [denom]; linarith
        have hdiv : ((n1 : ℝ) + (n2 : ℝ)) * (δgap / (2 * denom)) =
            (((n1 : ℝ) + (n2 : ℝ)) / denom) * (δgap / 2) := by
          field_simp [hdenom_pos.ne']
        rw [hdiv]
        have hfrac : ((n1 : ℝ) + (n2 : ℝ)) / denom < 1 := (div_lt_one hdenom_pos).mpr hlt
        nlinarith
      dsimp only [δgap] at h1 ⊢
      linarith
    nlinarith [hw_pos, hS₁_lb, hS₂_ub, hmargin_net]
  have hex_n : ∃ n ∈ S_N, 0 < score n := by
    by_contra hno
    push Not at hno
    have hle0 : ∑ n ∈ S_N, w n * score n ≤ 0 :=
      Finset.sum_nonpos fun n hn => mul_nonpos_of_nonneg_of_nonpos (hw_nn n) (hno n hn)
    linarith
  obtain ⟨n, hn_mem, hn_score⟩ := hex_n
  have hn_mem' := Finset.mem_filter.mp hn_mem
  have hn_Ioc := Finset.mem_Ioc.mp hn_mem'.1
  have hn_modW : Nat.ModEq W n v₀ := hn_mem'.2
  have hn_small : ∀ p, p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ ε * log (N : ℝ) → Nat.ModEq p n (r p) := by
    intro p hp
    have hpS : p ∈ S_sm := (mem_smallFinset_iff hε_pos hN1).mpr hp
    have hdvd : p ∣ W := Finset.dvd_prod_of_mem _ hpS
    exact (hn_modW.of_dvd hdvd).trans (hv₀ p hpS)
  have hscore_le : score n ≤ ((univ.filter (fun i : Fin 9 => 0 < cblk n i)).card : ℝ) - 1 := by
    have h1 :
        (∑ a : Fin 9 × Fin (K' + 1), if (n + h a).Prime then (1 : ℝ) else 0) =
        ∑ i : Fin 9, (cblk n i : ℝ) := by
      rw [Fintype.sum_prod_type]
      congr 1; ext i
      simp only [cblk, Finset.sum_boole]
    have h2 :
        (∑ i : Fin 9, ∑ u : Fin (K' + 1),
          ∑ v ∈ univ.filter (fun v : Fin (K' + 1) => u < v),
            if (n + h (i, u)).Prime ∧ (n + h (i, v)).Prime then (1 : ℝ) else 0) =
        ∑ i : Fin 9, ((cblk n i * (cblk n i - 1) / 2 : ℕ) : ℝ) := by
      congr 1; ext i
      exact sum_pairs_eq_choose (fun u : Fin (K' + 1) => (n + h (i, u)).Prime)
    have h3 :
        (∑ i : Fin 9, ((cblk n i : ℝ) - ((cblk n i * (cblk n i - 1) / 2 : ℕ) : ℝ))) ≤
        ∑ i : Fin 9, if 0 < cblk n i then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun i _ => block_indicator_le (cblk n i)
    have h4 :
        (∑ i : Fin 9, if 0 < cblk n i then (1 : ℝ) else 0) =
        ((univ.filter (fun i : Fin 9 => 0 < cblk n i)).card : ℝ) := by
      rw [Finset.sum_boole]
    dsimp only [score]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    linarith
  have hcard_gt : 1 < (univ.filter (fun i : Fin 9 => 0 < cblk n i)).card := by
    have hR : (1 : ℝ) < ((univ.filter (fun i : Fin 9 => 0 < cblk n i)).card : ℝ) := by
      linarith
    exact_mod_cast hR
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard_gt
  have hi_pos : 0 < cblk n i := (Finset.mem_filter.mp hi).2
  have hj_pos : 0 < cblk n j := (Finset.mem_filter.mp hj).2
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hi_pos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hj_pos
  have hu_prime : (n + h (i, u)).Prime := (Finset.mem_filter.mp hu).2
  have hv_prime : (n + h (j, v)).Prime := (Finset.mem_filter.mp hv).2
  refine ⟨n, hn_Ioc.1, hn_Ioc.2, hn_small, ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨(i, u), (j, v), hlt, hu_prime, hv_prime⟩
  · exact ⟨(j, v), (i, u), hgt, hv_prime, hu_prime⟩

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1
