import FormalConjectures.ErdosProblems.«357»

-- Reduction Erdos357.erdos_357.variants.infinite_set_density.R2 of Erdős Problem 357 — infinite set density
-- Credit: @SirMacke

/-!
# Second reduction of Erdős Problem 357 (infinite_set_density): almost linear windows

`H1` is a regularity lemma about strictly increasing sequences of naturals and has nothing to do with
sums: if `a n ≤ C n`, then some window of length at least `n / K` inside `[0, n]` is `ε`-almost linear.

`H2` is the arithmetic core. It asks for two different blocks with equal sums, but only for finite
sequences that are already `ε`-almost linear, where `ε` may be chosen depending on the slope bound `C`.
This extra hypothesis is not available in the first reduction, whose core treats all sequences of
linear growth. `H2` remains an open statement.
-/

namespace OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R2

/-- Regularity: linear growth forces an almost linear window of proportional length. -/
def H1 : Prop :=
  ∀ (C : ℕ) (ε : ℝ), 0 < ε → ∃ K N : ℕ, ∀ n ≥ N, ∀ a : ℕ → ℕ, StrictMono a → a n ≤ C * n →
    ∃ (i₀ L : ℕ) (s : ℝ), n ≤ K * L ∧ i₀ + L ≤ n ∧ 1 ≤ s ∧ s ≤ 2 * C ∧
      ∀ i ≤ L, |(a (i₀ + i) : ℝ) - a i₀ - s * i| ≤ ε * L

/-- Collision of block sums for almost linear sequences. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ N : ℕ, ∀ L ≥ N, ∀ (a : ℕ → ℕ) (s : ℝ), StrictMono a →
    a 0 ≤ K * L → 1 ≤ s → s ≤ 2 * C → (∀ i ≤ L, |(a i : ℝ) - a 0 - s * i| ≤ ε * L) →
    ∃ u v x y : ℕ, u < v ∧ v ≤ L ∧ x < y ∧ y ≤ L ∧ (u ≠ x ∨ v ≠ y) ∧
      (∑ i ∈ Finset.Ico u v, a i) = ∑ i ∈ Finset.Ico x y, a i

-- Source: proofs/Erdos357.erdos_357.variants.infinite_set_density.R1.H1.lean on main (the lemmas pd, key,
-- pos, blocks and density_of_growth below are taken from it)
-- Credit: @ehsanmok
open Filter

open scoped Classical in
theorem pd (B : Set ℕ) (N : ℕ) :
    B.partialDensity Set.univ N = (((Finset.range N).filter (fun n => n ∈ B)).card : ℝ) / N := by
  have h1 : (B ∩ Set.univ) ∩ Set.Iio N = (((Finset.range N).filter (fun n => n ∈ B) : Finset ℕ) : Set ℕ) := by
    ext x; simp [and_comm]
  have h2 : ((Set.univ : Set ℕ) ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  show (((B ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) / (((Set.univ : Set ℕ) ∩ Set.Iio N).ncard : ℝ) = _
  rw [h2, h1, Set.ncard_coe_finset]

open scoped Classical in
theorem key (B : Set ℕ) :
    B.HasDensity 0 ↔ ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        m * ((Finset.range N).filter (fun n => n ∈ B)).card ≤ N := by
  constructor
  · intro h m hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have h' : Tendsto (fun b : ℕ => B.partialDensity Set.univ b) atTop (nhds 0) := h
    have hev := h'.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / m by positivity))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    have hle := hN₀ N (by omega)
    rw [pd] at hle
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_div_iff₀ hNR hmR] at hle
    have : ((m * ((Finset.range N).filter (fun n => n ∈ B)).card : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · intro h
    show Tendsto (fun b : ℕ => B.partialDensity Set.univ b) atTop (nhds 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hmR : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by exact_mod_cast hmR
    obtain ⟨N₀, hN₀⟩ := h m hm1
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    have hle := hN₀ N (by omega)
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [pd, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hle' : (m : ℝ) * ((Finset.range N).filter (fun n => n ∈ B)).card ≤ N := by exact_mod_cast hle
    have h1m : 1 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hmR]
      rw [div_lt_iff₀ hε] at hm
      linarith
    calc (((Finset.range N).filter (fun n => n ∈ B)).card : ℝ) / N ≤ 1 / m := by
          rw [div_le_div_iff₀ hNR hmR]; linarith
      _ < ε := h1m

theorem pos (A : ℕ → ℕ) (hD : Erdos357.HasDistinctSums A) (i : ℕ) : 0 < A i := by
  rcases Nat.eq_zero_or_pos (A i) with h | h
  · exfalso
    have hE : (∅ : Finset ℕ) ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
      simp only [Set.mem_setOf_eq, Finset.coe_empty]; exact Set.ordConnected_empty
    have hS : ({i} : Finset ℕ) ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
      simp only [Set.mem_setOf_eq, Finset.coe_singleton]; exact Set.ordConnected_singleton
    have := hD hE hS (by simp [h])
    exact absurd this.symm (Finset.singleton_ne_empty i)
  · exact h

theorem blocks (A : ℕ → ℕ) (hD : Erdos357.HasDistinctSums A) :
    ∀ u₁ v₁ u₂ v₂ : ℕ, u₁ < v₁ → u₂ < v₂ →
      (∑ i ∈ Finset.Ico u₁ v₁, A i) = (∑ i ∈ Finset.Ico u₂ v₂, A i) →
      u₁ = u₂ ∧ v₁ = v₂ := by
  intro u₁ v₁ u₂ v₂ h1 _ hs
  have m1 : Finset.Ico u₁ v₁ ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
    simp only [Set.mem_setOf_eq, Finset.coe_Ico]; exact Set.ordConnected_Ico
  have m2 : Finset.Ico u₂ v₂ ∈ {J : Finset ℕ | (J : Set ℕ).OrdConnected} := by
    simp only [Set.mem_setOf_eq, Finset.coe_Ico]; exact Set.ordConnected_Ico
  have he : Finset.Ico u₁ v₁ = Finset.Ico u₂ v₂ := hD m1 m2 hs
  have he' : Set.Ico u₁ v₁ = Set.Ico u₂ v₂ := by
    rw [← Finset.coe_Ico, ← Finset.coe_Ico, he]
  exact (Set.Ico_eq_Ico_iff (Or.inl h1)).mp he'

open scoped Classical in
theorem density_of_growth (A : ℕ → ℕ)
    (hg : ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M * k ≤ A k) : (Set.range A).HasDensity 0 := by
  rw [key]
  intro m hm
  obtain ⟨K, hK⟩ := hg (2 * m)
  refine ⟨2 * m * (K + 1), fun N hN => ?_⟩
  have hsub : (Finset.range N).filter (fun n => n ∈ Set.range A) ⊆
      (Finset.range (K + N / (2 * m) + 1)).image A := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxN, k, rfl⟩ := hx
    rw [Finset.mem_image]
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_range]
    by_cases hk : K ≤ k
    · have h1 := hK k hk
      have h2 : k ≤ N / (2 * m) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        rw [mul_comm]; omega
      omega
    · exact lt_of_lt_of_le (Nat.lt_of_not_le hk) (by rw [add_assoc]; exact Nat.le_add_right _ _)
  have hc : ((Finset.range N).filter (fun n => n ∈ Set.range A)).card ≤ K + N / (2 * m) + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hq : 2 * m * (N / (2 * m)) ≤ N := Nat.mul_div_le N (2 * m)
  calc m * ((Finset.range N).filter (fun n => n ∈ Set.range A)).card
      ≤ m * (K + N / (2 * m) + 1) := Nat.mul_le_mul_left m hc
    _ ≤ N := by nlinarith

theorem main : H1 → H2 → type_of% @Erdos357.erdos_357.variants.infinite_set_density := by
  intro h1 h2 A hA hD
  refine density_of_growth A fun M => ?_
  by_contra hno
  push Not at hno
  obtain ⟨ε, hε, h2⟩ := h2 M
  obtain ⟨K, N₁, h1⟩ := h1 M ε hε
  obtain ⟨N₂, h2⟩ := h2 (M * K)
  obtain ⟨n, hn, hAn⟩ := hno (N₁ + K * N₂ + 1)
  obtain ⟨i₀, L, s, hnL, hiL, hs1, hs2, hlin⟩ := h1 n (by omega) A hA hAn.le
  have hL : N₂ ≤ L := by
    by_contra hlt
    have : K * L ≤ K * N₂ := Nat.mul_le_mul_left K (by omega)
    omega
  have h0 : A (i₀ + 0) ≤ M * K * L :=
    calc A (i₀ + 0) ≤ A n := hA.monotone (by omega)
      _ ≤ M * n := hAn.le
      _ ≤ M * (K * L) := Nat.mul_le_mul_left M hnL
      _ = M * K * L := by ring
  obtain ⟨u, v, x, y, huv, -, hxy, -, hne, he⟩ := h2 L hL (fun i => A (i₀ + i)) s
    (fun i j hij => hA (by omega)) h0 hs1 hs2 (fun i hi => by simpa using hlin i hi)
  simp only [Finset.sum_Ico_add] at he
  have := blocks A hD _ _ _ _ (by omega) (by omega) he
  omega

end OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R2
