import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2_H1_R1
import Mathlib

/-!
Finite Varnavides averaging. If `M ≤ 4 t`, the singleton `{1}` breaks the hypothesis. If
`N ≤ M ^ 4`, the pairs `(x, 0)` already give `N ^ 2 ≤ M ^ 8`. Otherwise put `S = N / (4 M ^ 2)` and
look at the progressions `a + s j` (`1 ≤ j ≤ M`, `1 ≤ s ≤ S`). An averaging count shows that at
least `S (N - 1) / (4 t)` of them meet `A` in at least `M / (4 t)` points. Each such progression
gives a `k`-term progression of `A`, and each `k`-term progression comes from at most `M ^ 2` of
them.
-/

namespace OMA.E142V

theorem arith (t M N S X Ac Ap G P : ℝ) (ht2 : 2 ≤ t) (htM : t ≤ M) (hMr : 9 ≤ M)
    (hNA : N ≤ t * Ac) (Q1 : 4 * t * S * Ap ≤ 4 * t * G + P) (R2 : P ≤ (N + 1) * S)
    (R3 : Ac ≤ Ap + 2 * (S * M)) (R4 : 4 * (M * M) * S ≤ N) (R5 : N ≤ 8 * (M * M) * S)
    (R6 : G ≤ X * (M * M)) (hN8 : 8 * (M * M) ≤ N) (hS0 : 0 ≤ S) (hX0 : 0 ≤ X) (hN0 : 0 ≤ N) :
    N ^ 2 ≤ M ^ 8 * X := by
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have p2 := mul_le_mul_of_nonneg_left R3 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht0) hS0)
  have p3 := mul_le_mul_of_nonneg_left hNA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hS0)
  have p4a := mul_le_mul_of_nonneg_right htM
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hM0) hS0) hS0)
  have p4b := mul_le_mul_of_nonneg_left R4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS0)
  have hG : S * (N - 1) ≤ 4 * t * G := by linarith
  have r1 := mul_le_mul_of_nonneg_left R6 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht0)
  have r2 := mul_le_mul_of_nonneg_right htM
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hX0 (mul_nonneg hM0 hM0)))
  have hX4 : S * (N - 1) ≤ 4 * M * (X * (M * M)) := by linarith
  have hM81 : (81 : ℝ) ≤ M * M := by
    have := mul_le_mul hMr hMr (by norm_num) hM0
    linarith
  have hN2 : (2 : ℝ) ≤ N := by linarith
  have q1 := mul_le_mul_of_nonneg_right R5 (by linarith : (0 : ℝ) ≤ N - 1)
  have q2 := mul_le_mul_of_nonneg_left hX4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (mul_nonneg hM0 hM0))
  have q3 : N ^ 2 ≤ 2 * (N * (N - 1)) := by
    have := mul_nonneg hN0 (sub_nonneg.mpr hN2)
    linarith [this, show N * (N - 2) = N ^ 2 - 2 * N by ring, show N * (N - 1) = N ^ 2 - N by ring]
  have h729 : (64 : ℝ) ≤ M * M * M := by
    have := mul_le_mul hM81 hMr (by norm_num) (mul_nonneg hM0 hM0)
    linarith
  have hM5X : (0 : ℝ) ≤ M ^ 5 * X := mul_nonneg (pow_nonneg hM0 5) hX0
  have q4 := mul_le_mul_of_nonneg_left h729 hM5X
  have e1 : 8 * (M * M) * S * (N - 1) = 8 * (M * M) * (S * (N - 1)) := by ring
  have e2 : 8 * (M * M) * (4 * M * (X * (M * M))) = 32 * (M ^ 5 * X) := by ring
  have e3 : M ^ 5 * X * (M * M * M) = M ^ 8 * X := by ring
  have e4 : M ^ 5 * X * 64 = 64 * (M ^ 5 * X) := by ring
  linarith

set_option maxHeartbeats 1000000 in
theorem varn : ∀ (k M : ℕ) (t : ℝ), 3 ≤ k → 2 ≤ t → t ≤ M →
    (∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M → (M : ℝ) ≤ 4 * t * B.card →
      ∃ x d : ℕ, 0 < d ∧ ∀ i ∈ Finset.range k, x + i * d ∈ B) →
    ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ t * A.card →
      (N : ℝ) ^ 2 ≤ (M : ℝ) ^ 8 *
        (((A ×ˢ Finset.range (N+1)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card : ℝ) := by
  intro k M t hk ht2 htM hyp N A hA hNA
  generalize hX : (A ×ˢ Finset.range (N+1)).filter
      (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A) = X
  classical
  have hXmem : ∀ a d : ℕ, a ∈ A → d ≤ N → (∀ i ∈ Finset.range k, a + i * d ∈ A) →
      (a, d) ∈ X := by
    intro a d ha hd hi
    rw [← hX, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨ha, Nat.lt_succ_of_le hd⟩, hi⟩
  have hM2 : 2 ≤ M := by exact_mod_cast ht2.trans htM
  have ht0 : (0 : ℝ) < t := by linarith
  have hM4 : 4 * t < (M : ℝ) := by
    by_contra h
    push_neg at h
    obtain ⟨x, d, hd, hx⟩ := hyp {1}
      (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      (by rw [Finset.card_singleton, Nat.cast_one, mul_one]; exact h)
    have h0 := hx 0 (Finset.mem_range.mpr (by omega))
    have h1 := hx 1 (Finset.mem_range.mpr (by omega))
    rw [Finset.mem_singleton] at h0 h1
    omega
  have hM9 : 9 ≤ M := by
    have h8 : (8 : ℝ) < M := by linarith
    have h8' : 8 < M := by exact_mod_cast h8
    omega
  have hMr : (9 : ℝ) ≤ M := by exact_mod_cast hM9
  have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    calc ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
      _ ≤ _ := by positivity
  by_cases hNM : N ≤ M ^ 4
  · have hApos : 0 < A.card := by
      rcases Nat.eq_zero_or_pos A.card with h | h
      · rw [h, Nat.cast_zero, mul_zero] at hNA
        have : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
        linarith
      · exact h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hApos
    have hX1 : 0 < X.card :=
      Finset.card_pos.mpr ⟨(x, 0), hXmem x 0 hx (Nat.zero_le _) (by intro i _; simpa using hx)⟩
    have hNr : (N : ℝ) ≤ (M : ℝ) ^ 4 := by exact_mod_cast hNM
    have hX1r : (1 : ℝ) ≤ X.card := by exact_mod_cast hX1
    calc (N : ℝ) ^ 2 ≤ ((M : ℝ) ^ 4) ^ 2 := by gcongr
      _ = (M : ℝ) ^ 8 * 1 := by ring
      _ ≤ (M : ℝ) ^ 8 * X.card := by gcongr
  push_neg at hNM
  have h81 : 81 ≤ M * M := Nat.mul_le_mul hM9 hM9
  have hN8 : 8 * (M * M) ≤ N := by
    have e : 8 * (M * M) ≤ M ^ 4 := by
      calc 8 * (M * M) ≤ (M * M) * (M * M) := Nat.mul_le_mul_right _ (by omega)
        _ = M ^ 4 := by ring
    omega
  obtain ⟨S, hSdef⟩ : ∃ S, S = N / (4 * (M * M)) := ⟨_, rfl⟩
  have hS4 : 4 * (M * M) * S ≤ N := by rw [hSdef]; exact Nat.mul_div_le N _
  have hS1 : N < 4 * (M * M) * (S + 1) := by
    rw [hSdef]; exact Nat.lt_mul_div_succ N (by positivity)
  obtain ⟨SM, hSMdef⟩ : ∃ SM, SM = S * M := ⟨_, rfl⟩
  have hSMN : SM ≤ N := by
    have e : S * M ≤ 4 * (M * M) * S := by
      calc S * M = 1 * (S * M) := by ring
        _ ≤ (4 * M) * (S * M) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * (M * M) * S := by ring
    omega
  -- the middle part of `A`
  obtain ⟨A', hA'def⟩ : ∃ A' : Finset ℕ, A' = A.filter (fun x => SM ≤ x ∧ x + SM ≤ N) :=
    ⟨_, rfl⟩
  have hA'card : A.card ≤ A'.card + 2 * SM := by
    have hsub : A ⊆ A' ∪ (Finset.range SM ∪ Finset.Ioc (N - SM) N) := by
      intro x hx
      have hxN := Finset.mem_Icc.mp (hA hx)
      simp only [hA'def, Finset.mem_union, Finset.mem_range, Finset.mem_Ioc, Finset.mem_filter]
      by_cases h : SM ≤ x ∧ x + SM ≤ N
      · exact Or.inl ⟨hx, h⟩
      · right
        omega
    have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [Finset.card_range, Nat.card_Ioc] at hc
    omega
  obtain ⟨P, hPdef⟩ : ∃ P : Finset (ℕ × ℕ),
      P = (Finset.range (N + 1) ×ˢ Finset.Icc 1 S).filter (fun p => p.1 + p.2 * M ≤ N) :=
    ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : ℕ × ℕ → Finset ℕ,
      ∀ p, Bf p = (Finset.Icc 1 M).filter (fun j => p.1 + p.2 * j ∈ A) :=
    ⟨fun p => (Finset.Icc 1 M).filter (fun j => p.1 + p.2 * j ∈ A), fun _ => rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : Finset ((ℕ × ℕ) × ℕ),
      T = (P ×ˢ Finset.Icc 1 M).filter (fun q => q.1.1 + q.1.2 * q.2 ∈ A) := ⟨_, rfl⟩
  have hTsum : T.card = ∑ p ∈ P, (Bf p).card := by
    rw [hTdef, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hBf, Finset.card_filter]
  have hT1 : S * M * A'.card ≤ T.card := by
    have hU : ((Finset.Icc 1 S ×ˢ Finset.Icc 1 M) ×ˢ A').card = S * M * A'.card := by
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      simp
    rw [← hU]
    refine Finset.card_le_card_of_injOn (fun u => ((u.2 - u.1.1 * u.1.2, u.1.1), u.1.2)) ?_ ?_
    · intro u hu
      obtain ⟨⟨s, j⟩, x⟩ := u
      have hu' : ((s, j), x) ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 M) ×ˢ A' := by
        simpa only [Finset.mem_coe] using hu
      simp only [Finset.mem_product, Finset.mem_Icc, hA'def, Finset.mem_filter] at hu'
      obtain ⟨⟨⟨hs1, hs2⟩, hj1, hj2⟩, hxA, hx1, hx2⟩ := hu'
      have e1 : s * j ≤ S * M := Nat.mul_le_mul hs2 hj2
      have e2 : s * M ≤ S * M := Nat.mul_le_mul_right M hs2
      suffices h : ((x - s * j, s), j) ∈ T by simpa only [Finset.mem_coe] using h
      rw [hTdef]
      simp only [Finset.mem_filter, Finset.mem_product, hPdef, Finset.mem_range, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · omega
      · rw [Nat.sub_add_cancel (by omega)]
        exact hxA
    · intro u hu v hv huv
      obtain ⟨⟨s, j⟩, x⟩ := u
      obtain ⟨⟨s', j'⟩, x'⟩ := v
      have hu' : ((s, j), x) ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 M) ×ˢ A' := by
        simpa only [Finset.mem_coe] using hu
      have hv' : ((s', j'), x') ∈ (Finset.Icc 1 S ×ˢ Finset.Icc 1 M) ×ˢ A' := by
        simpa only [Finset.mem_coe] using hv
      simp only [Finset.mem_product, Finset.mem_Icc, hA'def, Finset.mem_filter] at hu' hv'
      obtain ⟨⟨⟨hs1, hs2⟩, hj1, hj2⟩, hxA, hx1, hx2⟩ := hu'
      obtain ⟨⟨⟨hs1', hs2'⟩, hj1', hj2'⟩, hxA', hx1', hx2'⟩ := hv'
      simp only [Prod.mk.injEq] at huv
      obtain ⟨⟨h1, rfl⟩, rfl⟩ := huv
      have e1 : s * j ≤ S * M := Nat.mul_le_mul hs2 hj2
      have hxx : x = x' := by omega
      subst hxx
      rfl
  obtain ⟨G, hGdef⟩ : ∃ G : Finset (ℕ × ℕ),
      G = P.filter (fun p => (M : ℝ) ≤ 4 * t * (Bf p).card) := ⟨_, rfl⟩
  have hsum4 : 4 * t * (∑ p ∈ P, ((Bf p).card : ℝ)) ≤ 4 * t * (G.card * M) + P.card * M := by
    have hsplit := Finset.sum_filter_add_sum_filter_not P
      (fun p => (M : ℝ) ≤ 4 * t * (Bf p).card) (fun p => ((Bf p).card : ℝ))
    rw [← hGdef] at hsplit
    have h1 : (∑ p ∈ G, ((Bf p).card : ℝ)) ≤ G.card * M := by
      have h := Finset.sum_le_card_nsmul G (fun p => ((Bf p).card : ℝ)) (M : ℝ) (fun p _ => by
        have hb : (Bf p).card ≤ M := by
          rw [hBf]
          exact (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast hb)
      simpa [nsmul_eq_mul] using h
    have h2 : 4 * t * (∑ p ∈ P.filter (fun p => ¬ (M : ℝ) ≤ 4 * t * (Bf p).card),
        ((Bf p).card : ℝ)) ≤ P.card * M := by
      rw [Finset.mul_sum]
      have h := Finset.sum_le_card_nsmul (P.filter (fun p => ¬ (M : ℝ) ≤ 4 * t * (Bf p).card))
        (fun p => 4 * t * ((Bf p).card : ℝ)) (M : ℝ) (fun p hp => by
          have hp' := (Finset.mem_filter.mp hp).2
          push_neg at hp'
          exact hp'.le)
      rw [nsmul_eq_mul] at h
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_filter_le _ _
    rw [← hsplit, mul_add]
    have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * t)
    linarith
  have hGX : G.card ≤ X.card * (M * M) := by
    have hc : ∀ p ∈ G, ∃ xd : ℕ × ℕ, 0 < xd.2 ∧ ∀ i ∈ Finset.range k, xd.1 + i * xd.2 ∈ Bf p := by
      intro p hp
      rw [hGdef, Finset.mem_filter] at hp
      obtain ⟨x, d, hd, hx⟩ := hyp (Bf p) (by rw [hBf]; exact Finset.filter_subset _ _) hp.2
      exact ⟨(x, d), hd, hx⟩
    choose! g hg0 hg using hc
    have hcard : (X ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).card = X.card * (M * M) := by
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc]
      simp
    rw [← hcard]
    refine Finset.card_le_card_of_injOn
      (fun p => ((p.1 + p.2 * (g p).1, p.2 * (g p).2), ((g p).1, (g p).2))) ?_ ?_
    · intro p hp
      have hp' : p ∈ G := by simpa only [Finset.mem_coe] using hp
      suffices h : ((p.1 + p.2 * (g p).1, p.2 * (g p).2), ((g p).1, (g p).2)) ∈
          X ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M) by
        simpa only [Finset.mem_coe] using h
      have hpP : p ∈ P := by
        rw [hGdef] at hp'
        exact (Finset.mem_filter.mp hp').1
      rw [hPdef] at hpP
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hpP
      obtain ⟨⟨hpa, hps1, hps2⟩, hpM⟩ := hpP
      have hd0 := hg0 p hp'
      have h0 := hg p hp' 0 (Finset.mem_range.mpr (by omega))
      have h1 := hg p hp' 1 (Finset.mem_range.mpr (by omega))
      rw [hBf, Finset.mem_filter, Finset.mem_Icc] at h0 h1
      simp only [zero_mul, add_zero, one_mul] at h0 h1
      obtain ⟨⟨h0a, h0b⟩, h0A⟩ := h0
      obtain ⟨⟨h1a, h1b⟩, -⟩ := h1
      have hdM : (g p).2 ≤ M := by omega
      have hmul : p.2 * (g p).2 ≤ p.2 * M := Nat.mul_le_mul_left _ hdM
      refine Finset.mem_product.mpr ⟨hXmem _ _ h0A (by omega) ?_,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h0a, h0b⟩, Finset.mem_Icc.mpr ⟨hd0, hdM⟩⟩⟩
      intro i hi
      have hi' := hg p hp' i hi
      rw [hBf, Finset.mem_filter] at hi'
      have e : p.1 + p.2 * (g p).1 + i * (p.2 * (g p).2) =
          p.1 + p.2 * ((g p).1 + i * (g p).2) := by ring
      rw [e]
      exact hi'.2
    · intro p hp q hq hpq
      have hq' : q ∈ G := by simpa only [Finset.mem_coe] using hq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hpq
      have hd0 := hg0 q hq'
      rw [h4] at h2
      have hs : p.2 = q.2 := Nat.eq_of_mul_eq_mul_right hd0 h2
      rw [hs, h3] at h1
      have ha : p.1 = q.1 := by omega
      exact Prod.ext ha hs
  have hPc : P.card ≤ (N + 1) * S := by
    rw [hPdef]
    exact (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
      simp)
  -- real arithmetic
  have hTr : (T.card : ℝ) = ∑ p ∈ P, ((Bf p).card : ℝ) := by rw [hTsum, Nat.cast_sum]
  have hT1r : (S : ℝ) * M * A'.card ≤ T.card := by exact_mod_cast hT1
  have Q0 := mul_le_mul_of_nonneg_left hT1r (by positivity : (0 : ℝ) ≤ 4 * t)
  rw [hTr] at Q0
  have Q1M : (4 * t * S * A'.card) * (M : ℝ) ≤ (4 * t * G.card + P.card) * M := by linarith
  have Q1 : 4 * t * S * (A'.card : ℝ) ≤ 4 * t * G.card + P.card :=
    le_of_mul_le_mul_right Q1M (by positivity)
  have R2 : (P.card : ℝ) ≤ (N + 1) * S := by exact_mod_cast hPc
  have R3 : (A.card : ℝ) ≤ A'.card + 2 * (S * M) := by
    rw [hSMdef] at hA'card
    exact_mod_cast hA'card
  have R4 : 4 * ((M : ℝ) * M) * S ≤ N := by exact_mod_cast hS4
  have h1r : (N : ℝ) < 4 * ((M : ℝ) * M) * (S + 1) := by exact_mod_cast hS1
  have hN8r : 8 * ((M : ℝ) * M) ≤ N := by exact_mod_cast hN8
  have R5 : (N : ℝ) ≤ 8 * ((M : ℝ) * M) * S := by linarith
  have R6 : (G.card : ℝ) ≤ X.card * ((M : ℝ) * M) := by exact_mod_cast hGX
  exact arith t M N S X.card A.card A'.card G.card P.card ht2 htM hMr hNA Q1 R2 R3 R4 R5 R6 hN8r
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end OMA.E142V

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2_H1_R1.H2 :=
  OMA.E142V.varn
