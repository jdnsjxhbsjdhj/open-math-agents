import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H2

open Metric

private lemma sum_range_extend {N₁ N : ℕ} (hN : N₁ ≤ N) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, N₁ < k → c k = 0) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range (N + 1), c k * g k) = ∑ k ∈ Finset.range (N₁ + 1), c k * g k := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_
  intro k _ hk
  have hgt : N₁ < k := by
    rw [Finset.mem_range] at hk
    omega
  rw [hc k hgt, zero_mul]

private lemma sum_range_extend_abs {N₁ N : ℕ} (hN : N₁ ≤ N) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, N₁ < k → c k = 0) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.range (N + 1), w k * |c k|) = ∑ k ∈ Finset.range (N₁ + 1), w k * |c k| := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_
  intro k _ hk
  have hgt : N₁ < k := by
    rw [Finset.mem_range] at hk
    omega
  rw [hc k hgt, abs_zero, mul_zero]

private lemma prod4_decomp {m n : ℕ} (p : ℝ × ℝ × (Fin m → ℝ) × (Fin n → ℝ)) :
    p = p.1 • ((1 : ℝ), (0 : ℝ), (0 : Fin m → ℝ), (0 : Fin n → ℝ)) +
        p.2.1 • ((0 : ℝ), (1 : ℝ), (0 : Fin m → ℝ), (0 : Fin n → ℝ)) +
        (∑ i : Fin m, p.2.2.1 i • ((0 : ℝ), (0 : ℝ), Pi.single i (1 : ℝ), (0 : Fin n → ℝ))) +
        (∑ j : Fin n, p.2.2.2 j • ((0 : ℝ), (0 : ℝ), (0 : Fin m → ℝ), Pi.single j (1 : ℝ))) := by
  rcases p with ⟨p0, p1, pr, ps⟩
  apply Prod.ext
  · simp [Prod.fst_sum]
  apply Prod.ext
  · simp [Prod.fst_sum, Prod.snd_sum]
  apply Prod.ext
  · ext i
    simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  · ext j
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem h2_proof : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro m n a b w B δ hw hB hδ hdual
  let E := ℝ × ℝ × (Fin m → ℝ) × (Fin n → ℝ)
  let mkPt : (N : ℕ) → (ℕ → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → E :=
    fun N c r s =>
      (∑ k ∈ Finset.range (N + 1), c k,
       ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k,
       fun i => (∑ k ∈ Finset.range (N + 1), c k * a k i) + r i,
       fun j => (∑ k ∈ Finset.range (N + 1), c k * b k j) + s j)
  let S : Set E := { p | ∃ (N : ℕ) (c : ℕ → ℝ) (r : Fin m → ℝ) (s : Fin n → ℝ),
    (∀ k : ℕ, N < k → c k = 0) ∧
    (∑ k ∈ Finset.range (N + 1), w k * |c k|) ≤ B ∧
    (∀ i : Fin m, 0 ≤ r i) ∧
    (∀ j : Fin n, 0 ≤ s j) ∧
    p = mkPt N c r s }
  have h0S : (0 : E) ∈ S := by
    refine ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => rfl, ?_, fun _ => le_rfl,
      fun _ => le_rfl, ?_⟩
    · simp [hB.le]
    · ext <;> simp [mkPt]
  have hS_conv : Convex ℝ S := by
    rintro p₁ ⟨N₁, c₁, r₁, s₁, hc₁z, hc₁n, hr₁, hs₁, rfl⟩
      p₂ ⟨N₂, c₂, r₂, s₂, hc₂z, hc₂n, hr₂, hs₂, rfl⟩
      t₁ t₂ ht₁ ht₂ ht
    let N : ℕ := max N₁ N₂
    have hN₁ : N₁ ≤ N := le_max_left _ _
    have hN₂ : N₂ ≤ N := le_max_right _ _
    let c : ℕ → ℝ := fun k => t₁ * c₁ k + t₂ * c₂ k
    let r : Fin m → ℝ := fun i => t₁ * r₁ i + t₂ * r₂ i
    let s : Fin n → ℝ := fun j => t₁ * s₁ j + t₂ * s₂ j
    refine ⟨N, c, r, s, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      dsimp [c]
      rw [hc₁z k (lt_of_le_of_lt hN₁ hk), hc₂z k (lt_of_le_of_lt hN₂ hk)]
      ring
    · have htri : ∀ k ∈ Finset.range (N + 1),
          w k * |c k| ≤ t₁ * (w k * |c₁ k|) + t₂ * (w k * |c₂ k|) := by
        intro k _
        have hw_pos := hw k
        have habs : |t₁ * c₁ k + t₂ * c₂ k| ≤ t₁ * |c₁ k| + t₂ * |c₂ k| := by
          calc
            |t₁ * c₁ k + t₂ * c₂ k| ≤ |t₁ * c₁ k| + |t₂ * c₂ k| := abs_add_le _ _
            _ = t₁ * |c₁ k| + t₂ * |c₂ k| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂]
        dsimp [c]
        calc
          w k * |t₁ * c₁ k + t₂ * c₂ k| ≤ w k * (t₁ * |c₁ k| + t₂ * |c₂ k|) := by gcongr
          _ = t₁ * (w k * |c₁ k|) + t₂ * (w k * |c₂ k|) := by ring
      calc
        (∑ k ∈ Finset.range (N + 1), w k * |c k|)
            ≤ ∑ k ∈ Finset.range (N + 1), (t₁ * (w k * |c₁ k|) + t₂ * (w k * |c₂ k|)) :=
              Finset.sum_le_sum htri
        _ = t₁ * (∑ k ∈ Finset.range (N + 1), w k * |c₁ k|) +
            t₂ * (∑ k ∈ Finset.range (N + 1), w k * |c₂ k|) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = t₁ * (∑ k ∈ Finset.range (N₁ + 1), w k * |c₁ k|) +
            t₂ * (∑ k ∈ Finset.range (N₂ + 1), w k * |c₂ k|) := by
              rw [sum_range_extend_abs hN₁ hc₁z w, sum_range_extend_abs hN₂ hc₂z w]
        _ ≤ t₁ * B + t₂ * B := by gcongr
        _ = B := by nlinarith
    · intro i
      dsimp [r]
      exact add_nonneg (mul_nonneg ht₁ (hr₁ i)) (mul_nonneg ht₂ (hr₂ i))
    · intro j
      dsimp [s]
      exact add_nonneg (mul_nonneg ht₁ (hs₁ j)) (mul_nonneg ht₂ (hs₂ j))
    · apply Prod.ext
      · change t₁ * (∑ k ∈ Finset.range (N₁ + 1), c₁ k) +
            t₂ * (∑ k ∈ Finset.range (N₂ + 1), c₂ k) =
          ∑ k ∈ Finset.range (N + 1), (t₁ * c₁ k + t₂ * c₂ k)
        have h1 : (∑ k ∈ Finset.range (N + 1), c₁ k) = ∑ k ∈ Finset.range (N₁ + 1), c₁ k := by
          simpa using sum_range_extend hN₁ hc₁z (fun _ => 1)
        have h2 : (∑ k ∈ Finset.range (N + 1), c₂ k) = ∑ k ∈ Finset.range (N₂ + 1), c₂ k := by
          simpa using sum_range_extend hN₂ hc₂z (fun _ => 1)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
      apply Prod.ext
      · change t₁ * (∑ k ∈ Finset.range (N₁ + 1), (-1 : ℝ) ^ k * c₁ k) +
            t₂ * (∑ k ∈ Finset.range (N₂ + 1), (-1 : ℝ) ^ k * c₂ k) =
          ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * (t₁ * c₁ k + t₂ * c₂ k)
        have hrew : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * (t₁ * c₁ k + t₂ * c₂ k)) =
            t₁ * (∑ k ∈ Finset.range (N + 1), c₁ k * (-1 : ℝ) ^ k) +
            t₂ * (∑ k ∈ Finset.range (N + 1), c₂ k * (-1 : ℝ) ^ k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hrew, sum_range_extend hN₁ hc₁z (fun k => (-1 : ℝ) ^ k),
          sum_range_extend hN₂ hc₂z (fun k => (-1 : ℝ) ^ k)]
        congr 1 <;> [congr 1; congr 1] <;> refine Finset.sum_congr rfl fun k _ => by ring
      apply Prod.ext
      · ext i
        change t₁ * ((∑ k ∈ Finset.range (N₁ + 1), c₁ k * a k i) + r₁ i) +
            t₂ * ((∑ k ∈ Finset.range (N₂ + 1), c₂ k * a k i) + r₂ i) =
          (∑ k ∈ Finset.range (N + 1), (t₁ * c₁ k + t₂ * c₂ k) * a k i) +
            (t₁ * r₁ i + t₂ * r₂ i)
        have hrew : (∑ k ∈ Finset.range (N + 1), (t₁ * c₁ k + t₂ * c₂ k) * a k i) =
            t₁ * (∑ k ∈ Finset.range (N + 1), c₁ k * a k i) +
            t₂ * (∑ k ∈ Finset.range (N + 1), c₂ k * a k i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hrew, sum_range_extend hN₁ hc₁z (fun k => a k i),
          sum_range_extend hN₂ hc₂z (fun k => a k i)]
        ring
      · ext j
        change t₁ * ((∑ k ∈ Finset.range (N₁ + 1), c₁ k * b k j) + s₁ j) +
            t₂ * ((∑ k ∈ Finset.range (N₂ + 1), c₂ k * b k j) + s₂ j) =
          (∑ k ∈ Finset.range (N + 1), (t₁ * c₁ k + t₂ * c₂ k) * b k j) +
            (t₁ * s₁ j + t₂ * s₂ j)
        have hrew : (∑ k ∈ Finset.range (N + 1), (t₁ * c₁ k + t₂ * c₂ k) * b k j) =
            t₁ * (∑ k ∈ Finset.range (N + 1), c₁ k * b k j) +
            t₂ * (∑ k ∈ Finset.range (N + 1), c₂ k * b k j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hrew, sum_range_extend hN₁ hc₁z (fun k => b k j),
          sum_range_extend hN₂ hc₂z (fun k => b k j)]
        ring
  let target : E := ((1 : ℝ), (1 : ℝ), (0 : Fin m → ℝ), (0 : Fin n → ℝ))
  have hmem : target ∈ closure S := by
    by_contra hnot
    obtain ⟨f, u, hfS, hfu⟩ :=
      geometric_hahn_banach_closed_point hS_conv.closure isClosed_closure hnot
    let e0 : E := ((1 : ℝ), (0 : ℝ), (0 : Fin m → ℝ), (0 : Fin n → ℝ))
    let e1 : E := ((0 : ℝ), (1 : ℝ), (0 : Fin m → ℝ), (0 : Fin n → ℝ))
    let er : Fin m → E := fun i => ((0 : ℝ), (0 : ℝ), Pi.single i (1 : ℝ), (0 : Fin n → ℝ))
    let es : Fin n → E := fun j => ((0 : ℝ), (0 : ℝ), (0 : Fin m → ℝ), Pi.single j (1 : ℝ))
    let lam0 : ℝ := f e0
    let lam1 : ℝ := f e1
    let α : Fin m → ℝ := fun i => -f (er i)
    let β : Fin n → ℝ := fun j => -f (es j)
    have hf_eval : ∀ p : E,
        f p = lam0 * p.1 + lam1 * p.2.1 -
          (∑ i : Fin m, α i * p.2.2.1 i) - (∑ j : Fin n, β j * p.2.2.2 j) := by
      intro p
      conv_lhs => rw [prod4_decomp p]
      simp only [map_add, map_smul, map_sum, smul_eq_mul]
      dsimp [lam0, lam1, α, β, e0, e1, er, es]
      have hr : -(∑ i : Fin m, -f (er i) * p.2.2.1 i) = ∑ i : Fin m, p.2.2.1 i * f (er i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hs : -(∑ j : Fin n, -f (es j) * p.2.2.2 j) = ∑ j : Fin n, p.2.2.2 j * f (es j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      dsimp [er, es] at hr hs
      linarith
    have hu_pos : 0 < u := by
      have h0cl : (0 : E) ∈ closure S := subset_closure h0S
      have h0lt := hfS 0 h0cl
      simpa using h0lt
    have hα_nn : ∀ i : Fin m, 0 ≤ α i := by
      intro i
      by_contra hneg
      push Not at hneg
      let t : ℝ := (u + 1) / (-α i)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      let pt : E := mkPt 0 (fun _ => 0) (Pi.single i t) (fun _ => 0)
      have hptS : pt ∈ S := by
        refine ⟨0, fun _ => 0, Pi.single i t, fun _ => 0, fun _ _ => rfl, ?_, ?_,
          fun _ => le_rfl, rfl⟩
        · simp [hB.le]
        · intro i'
          by_cases h : i' = i
          · subst h; simp [ht_pos.le]
          · simp [Pi.single_eq_of_ne h]
      have hlt : f pt < u := hfS pt (subset_closure hptS)
      have hval : f pt = u + 1 := by
        rw [hf_eval pt]
        have hsum_r : (∑ i' : Fin m, α i' * pt.2.2.1 i') = α i * t := by
          dsimp [pt, mkPt]
          simp [Pi.single_apply]
        have hsum_s : (∑ j : Fin n, β j * pt.2.2.2 j) = 0 := by
          dsimp [pt, mkPt]
          simp
        have hp0 : pt.1 = 0 := by simp [pt, mkPt]
        have hp1 : pt.2.1 = 0 := by simp [pt, mkPt]
        rw [hp0, hp1, hsum_r, hsum_s]
        dsimp [t]
        have hne : α i ≠ 0 := by linarith
        field_simp [hne]
        ring
      linarith
    have hβ_nn : ∀ j : Fin n, 0 ≤ β j := by
      intro j
      by_contra hneg
      push Not at hneg
      let t : ℝ := (u + 1) / (-β j)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      let pt : E := mkPt 0 (fun _ => 0) (fun _ => 0) (Pi.single j t)
      have hptS : pt ∈ S := by
        refine ⟨0, fun _ => 0, fun _ => 0, Pi.single j t, fun _ _ => rfl, ?_,
          fun _ => le_rfl, ?_, rfl⟩
        · simp [hB.le]
        · intro j'
          by_cases h : j' = j
          · subst h; simp [ht_pos.le]
          · simp [Pi.single_eq_of_ne h]
      have hlt : f pt < u := hfS pt (subset_closure hptS)
      have hval : f pt = u + 1 := by
        rw [hf_eval pt]
        have hsum_r : (∑ i : Fin m, α i * pt.2.2.1 i) = 0 := by
          dsimp [pt, mkPt]
          simp
        have hsum_s : (∑ j' : Fin n, β j' * pt.2.2.2 j') = β j * t := by
          dsimp [pt, mkPt]
          simp [Pi.single_apply]
        have hp0 : pt.1 = 0 := by simp [pt, mkPt]
        have hp1 : pt.2.1 = 0 := by simp [pt, mkPt]
        rw [hp0, hp1, hsum_r, hsum_s]
        dsimp [t]
        have hne : β j ≠ 0 := by linarith
        field_simp [hne]
        ring
      linarith
    have hmode : ∀ k : ℕ,
        |lam0 + (-1 : ℝ) ^ k * lam1 -
          (∑ i : Fin m, α i * a k i) -
          (∑ j : Fin n, β j * b k j)| ≤ (u / B) * w k := by
      intro k
      have hwk : 0 < w k := hw k
      have hsign : ∀ σ : ℝ, |σ| = 1 →
          σ * (lam0 + (-1 : ℝ) ^ k * lam1 -
            (∑ i : Fin m, α i * a k i) -
            (∑ j : Fin n, β j * b k j)) ≤ (u / B) * w k := by
        intro σ hσ
        let ck : ℕ → ℝ := fun k' => if k' = k then σ * (B / w k) else 0
        let pk : E := mkPt k ck (fun _ => 0) (fun _ => 0)
        have hpkS : pk ∈ S := by
          refine ⟨k, ck, fun _ => 0, fun _ => 0, ?_, ?_, fun _ => le_rfl, fun _ => le_rfl, rfl⟩
          · intro k' hk'
            dsimp [ck]
            rw [if_neg (ne_of_gt hk')]
          · rw [Finset.sum_eq_single k]
            · dsimp [ck]
              rw [if_pos rfl, abs_mul, hσ, one_mul, abs_of_pos (div_pos hB hwk)]
              have hmul : w k * (B / w k) = B := mul_div_cancel₀ B hwk.ne'
              linarith
            · intro k' _ hne
              dsimp [ck]
              rw [if_neg hne, abs_zero, mul_zero]
            · intro hk_not
              exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_not
        have hlt : f pk < u := hfS pk (subset_closure hpkS)
        have hp0 : pk.1 = σ * (B / w k) := by
          dsimp [pk, mkPt]
          rw [Finset.sum_eq_single k]
          · simp [ck]
          · intro k' _ hne; simp [ck, hne]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
        have hp1 : pk.2.1 = (-1 : ℝ) ^ k * (σ * (B / w k)) := by
          dsimp [pk, mkPt]
          rw [Finset.sum_eq_single k]
          · simp [ck]
          · intro k' _ hne; simp [ck, hne]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
        have hpr : ∀ i : Fin m, pk.2.2.1 i = (σ * (B / w k)) * a k i := by
          intro i
          dsimp [pk, mkPt]
          rw [add_zero, Finset.sum_eq_single k]
          · simp [ck]
          · intro k' _ hne; simp [ck, hne]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
        have hps : ∀ j : Fin n, pk.2.2.2 j = (σ * (B / w k)) * b k j := by
          intro j
          dsimp [pk, mkPt]
          rw [add_zero, Finset.sum_eq_single k]
          · simp [ck]
          · intro k' _ hne; simp [ck, hne]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
        have hval : f pk = (B / w k) * (σ * (lam0 + (-1 : ℝ) ^ k * lam1 -
            (∑ i : Fin m, α i * a k i) - (∑ j : Fin n, β j * b k j))) := by
          rw [hf_eval pk, hp0, hp1]
          simp_rw [hpr, hps]
          have hsr : (∑ i : Fin m, α i * (σ * (B / w k) * a k i)) =
              (σ * (B / w k)) * (∑ i : Fin m, α i * a k i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hss : (∑ j : Fin n, β j * (σ * (B / w k) * b k j)) =
              (σ * (B / w k)) * (∑ j : Fin n, β j * b k j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsr, hss]
          ring
        rw [hval] at hlt
        have hBw : 0 < B / w k := div_pos hB hwk
        have hdiv : σ * (lam0 + (-1 : ℝ) ^ k * lam1 -
            (∑ i : Fin m, α i * a k i) - (∑ j : Fin n, β j * b k j)) ≤ u / (B / w k) := by
          rw [le_div_iff₀' hBw]
          linarith
        have hrew : u / (B / w k) = (u / B) * w k := by
          field_simp [hB.ne', hwk.ne']
        rwa [hrew] at hdiv
      rw [abs_le]
      constructor
      · have hm := hsign (-1) (by norm_num)
        linarith
      · have hp := hsign 1 (by norm_num)
        linarith
    have hbound := hdual α β lam0 lam1 (u / B) hα_nn hβ_nn hmode
    have hBu : B * (u / B) = u := mul_div_cancel₀ u hB.ne'
    have hft : f target = lam0 + lam1 := by
      rw [hf_eval target]
      simp [target]
    linarith
  obtain ⟨p, hpS, hpdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  rcases hpS with ⟨N, c, r, s, hcz, hcn, hr, hs, rfl⟩
  have h1_lt : dist target.1 (mkPt N c r s).1 < δ :=
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) hpdist
  have h2_lt : dist target.2 (mkPt N c r s).2 < δ :=
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) hpdist
  have h21_lt : dist target.2.1 (mkPt N c r s).2.1 < δ :=
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) h2_lt
  have h22_lt : dist target.2.2 (mkPt N c r s).2.2 < δ :=
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) h2_lt
  have h221_lt : dist target.2.2.1 (mkPt N c r s).2.2.1 < δ :=
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) h22_lt
  have h222_lt : dist target.2.2.2 (mkPt N c r s).2.2.2 < δ :=
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) h22_lt
  refine ⟨N, c, hcz, hcn, ?_, ?_, ?_, ?_⟩
  · dsimp only [target, mkPt] at h1_lt
    rw [Real.dist_eq, abs_sub_comm] at h1_lt
    exact h1_lt.le
  · dsimp only [target, mkPt] at h21_lt
    rw [Real.dist_eq, abs_sub_comm] at h21_lt
    exact h21_lt.le
  · intro i
    have hi : dist (target.2.2.1 i) ((mkPt N c r s).2.2.1 i) < δ :=
      lt_of_le_of_lt (dist_le_pi_dist _ _ i) h221_lt
    dsimp only [target, mkPt] at hi
    rw [Real.dist_eq] at hi
    have hle := (abs_le.mp hi.le).1
    have hri := hr i
    simp only [Pi.zero_apply] at hle
    linarith
  · intro j
    have hj : dist (target.2.2.2 j) ((mkPt N c r s).2.2.2 j) < δ :=
      lt_of_le_of_lt (dist_le_pi_dist _ _ j) h222_lt
    dsimp only [target, mkPt] at hj
    rw [Real.dist_eq] at hj
    have hle := (abs_le.mp hj.le).1
    have hsj := hs j
    simp only [Pi.zero_apply] at hle
    linarith

end OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H2.h2_proof
