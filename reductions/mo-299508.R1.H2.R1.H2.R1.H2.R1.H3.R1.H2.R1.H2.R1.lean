import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-299508.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2 via block decomposition
-- of [Rmin, Rmax] into length L = floor(m^(23/1000)) intervals, local Taylor + Dirichlet
-- residue-class splitting, and monotone grid-point counting of resonant blocks:
--   H1: Good-block cancellation (Taylor + Dirichlet residue split + Fejer + quadratic/cubic Weyl).
--   H2: Bad-block count for small Dirichlet denominators (q <= Q0) and quadratic resonances (g2).
--   H3: Bad-block count for cubic resonances (C3(r, q, p) with Q0 < q <= Q).
-- main proves the block-tail partition and combines H1, H2, H3 into the target exponential sum bound.

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Filter Real Finset
open scoped Topology

/-- Good-block cancellation for length `L = ⌊m ^ (23/1000)⌋₊` blocks avoiding the three resonant sets. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
  ∀ D : ℝ, (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D → D ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) →
  ∀ a : ℕ, ⌊D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000))⌋₊ + 1 ≤ a →
  a ≤ ⌊D / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)⌋₊ →
  ∀ k : ℤ, |k| ≤ (⌊(m : ℝ) ^ ((3 : ℝ) / 100000)⌋₊ : ℤ) →
  ∀ h : ℕ, 1 ≤ h → h ≤ ⌊(m : ℝ) ^ ((3 : ℝ) / 20000)⌋₊ →
  let M : ℝ := m; let A : ℝ := a
  let r₁ := ⌊M * A ^ 3 / (17 * D ^ 4)⌋₊
  let r₂ := ⌈2 * M * A ^ 3 / D ^ 4⌉₊
  let L := ⌊M ^ ((23 : ℝ) / 1000)⌋₊
  let Q := ⌊M ^ ((15 : ℝ) / 1000)⌋₊
  let Q₀ := ⌊M ^ ((12 : ℝ) / 1000)⌋₊
  let H := ⌊M ^ ((2 : ℝ) / 1000)⌋₊
  let α : ℝ → ℝ := fun r => -((h : ℝ) * A ^ 2 / 6) * r ^ (-(2 : ℝ))
  let g : ℝ → ℝ := fun r => (-(3 : ℝ) / 32 * (2 * M ^ ((1 : ℝ) / 4) * A ^ (-(5 : ℝ) / 4))) * r ^ (-(5 : ℝ) / 4)
  let C : ℕ → ℤ → ℝ → ℝ := fun q p r =>
    ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * (M * A ^ 3) ^ ((1 : ℝ) / 4)))) * r ^ (-(13 : ℝ) / 4) +
    ((q : ℝ) ^ 2 * ((p : ℝ) * (-(3 : ℝ) / 32 * (2 * M ^ ((1 : ℝ) / 4) * A ^ (-(5 : ℝ) / 4))))) * r ^ (-(5 : ℝ) / 4)
  ∀ i < (r₂ + 1 - r₁) / L, let s := r₁ + i * L;
  ¬ (∃ q ∈ Icc 1 Q₀, ∃ p : ℤ, |(q : ℝ) * α s - p| ≤ 1 / (Q : ℝ)) →
  ¬ (∃ k' ∈ Icc 1 (⌊M ^ ((4 : ℝ) / 10000) / 12⌋₊ * H), ∃ z : ℤ, |2 * (k' : ℝ) * g s - z| ≤ M ^ (-(5 : ℝ) / 1000)) →
  ¬ (∃ q ∈ Icc (Q₀ + 1) Q, ∃ p ∈ Icc ⌊(q : ℝ) * α r₁ - 1 / (Q : ℝ)⌋ ⌈(q : ℝ) * α r₂ + 1 / (Q : ℝ)⌉,
      |(q : ℝ) * α s - p| ≤ 1 / (Q : ℝ) ∧
      ∃ k'' ∈ Icc 1 (H * H), ∃ z : ℤ, |6 * (k'' : ℝ) * C q p s - z| ≤ M ^ (-(55 : ℝ) / 10000)) →
  ‖∑ t ∈ range L, Complex.exp (2 * Real.pi * Complex.I *
    ((((h : ℝ) * ((M * A ^ 3 / ((s + t : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) - A / 2 +
      (A ^ 2 / (6 * ((s + t : ℕ) : ℝ))) *
        (Int.fract (2 * M ^ ((1 : ℝ) / 4) * A ^ (-(5 : ℝ) / 4) * ((s + t : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) - k))) : ℝ) : ℂ))‖ ≤
    (1 : ℝ) / 10 * L * M ^ (-((1 : ℝ) / 5000))

/-- Bad-block grid count for small Dirichlet denominators and quadratic resonances. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ∀ D : ℝ, (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D →
      D ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) →
      ∀ a : ℕ, ⌊D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000))⌋₊ + 1 ≤ a →
        a ≤ ⌊D / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)⌋₊ →
        ∀ h : ℕ, 1 ≤ h → h ≤ ⌊(m : ℝ) ^ ((3 : ℝ) / 20000)⌋₊ →
          let Rmin := ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ))⌋₊
          let Rmax := ⌈2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)⌉₊
          let L := ⌊(m : ℝ) ^ ((23 : ℝ) / 1000)⌋₊
          let N_grid := (Rmax + 1 - Rmin) / L
          let alpha1 : ℝ → ℝ := fun r => -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / 6) * r ^ (-(2 : ℝ))
          let g2 : ℝ → ℝ := fun r =>
            (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))) * r ^ (-(5 : ℝ) / 4)
          (Set.ncard {i : ℕ | i < N_grid ∧
            ((∃ q ∈ Finset.Icc 1 ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊,
                ∃ p : ℤ, |(q : ℝ) * alpha1 ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)) ∨
             (∃ k' ∈ Finset.Icc 1 (⌊(m : ℝ) ^ ((4 : ℝ) / 10000) / 12⌋₊ * ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊),
                ∃ z : ℤ, |2 * (k' : ℝ) * g2 ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(5 : ℝ) / 1000)))} : ℝ) * (L : ℝ) ≤
            (2 : ℝ) / 10 * (2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) * (m : ℝ) ^ (-((1 : ℝ) / 5000))

/-- Bad-block grid count for cubic resonances. -/
def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ∀ D : ℝ, (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) ≤ D →
      D ≤ (m : ℝ) ^ ((3 : ℝ) / 10 + 2 / 1000000) →
      ∀ a : ℕ, ⌊D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000))⌋₊ + 1 ≤ a →
        a ≤ ⌊D / (m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)⌋₊ →
        ∀ h : ℕ, 1 ≤ h → h ≤ ⌊(m : ℝ) ^ ((3 : ℝ) / 20000)⌋₊ →
          let Rmin := ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ))⌋₊
          let Rmax := ⌈2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)⌉₊
          let L := ⌊(m : ℝ) ^ ((23 : ℝ) / 1000)⌋₊
          let N_grid := (Rmax + 1 - Rmin) / L
          let alpha1 : ℝ → ℝ := fun r => -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / 6) * r ^ (-(2 : ℝ))
          let C3 : ℕ → ℤ → ℝ → ℝ := fun q p r =>
            ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)))) *
              r ^ (-(13 : ℝ) / 4) +
            ((q : ℝ) ^ 2 * ((p : ℝ) * (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))))) *
              r ^ (-(5 : ℝ) / 4)
          (Set.ncard {i : ℕ | i < N_grid ∧
            ∃ q ∈ Finset.Icc (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ + 1) ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊,
              ∃ p ∈ Finset.Icc
                ⌊(q : ℝ) * alpha1 (Rmin : ℝ) - 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)⌋
                ⌈(q : ℝ) * alpha1 (Rmax : ℝ) + 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)⌉,
                |(q : ℝ) * alpha1 ((Rmin + i * L : ℕ) : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ∧
                ∃ k'' ∈ Finset.Icc 1 (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ * ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊),
                  ∃ z : ℤ, |6 * (k'' : ℝ) * C3 q p ((Rmin + i * L : ℕ) : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(55 : ℝ) / 10000)} : ℝ) * (L : ℝ) ≤
            (1 : ℝ) / 10 * (2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)) * (m : ℝ) ^ (-((1 : ℝ) / 5000))

lemma norm_exp_two_pi_I (x : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma sum_Icc_block_split {β : Type*} [AddCommMonoid β] (f : ℕ → β) (Rmin Rmax L : ℕ)
    (hL : 1 ≤ L) (hR : Rmin ≤ Rmax) :
    let N_grid := (Rmax + 1 - Rmin) / L
    ∑ r ∈ Finset.Icc Rmin Rmax, f r =
      (∑ i ∈ Finset.range N_grid, ∑ t ∈ Finset.range L, f (Rmin + i * L + t)) +
      ∑ r ∈ Finset.Ico (Rmin + N_grid * L) (Rmax + 1), f r := by
  dsimp only
  set N_grid := (Rmax + 1 - Rmin) / L
  have hNL_le : N_grid * L ≤ Rmax + 1 - Rmin := Nat.div_mul_le_self (Rmax + 1 - Rmin) L
  have hIcc : Finset.Icc Rmin Rmax = Finset.Ico Rmin (Rmax + 1) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  have hsplit : Finset.Ico Rmin (Rmax + 1) =
      Finset.Ico Rmin (Rmin + N_grid * L) ∪ Finset.Ico (Rmin + N_grid * L) (Rmax + 1) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico Rmin (Rmin + N_grid * L)) (Finset.Ico (Rmin + N_grid * L) (Rmax + 1)) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun r _ => ((r - Rmin) / L, (r - Rmin) % L)) ?_ ?_ ?_ ?_
  · intro r hr
    have hrI := Finset.mem_Ico.mp hr
    have hL0 : 0 < L := by omega
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨(Nat.div_lt_iff_lt_mul hL0).mpr (by omega), Nat.mod_lt _ hL0⟩
  · intro r1 hr1 r2 hr2 heq
    have h1 := Finset.mem_Ico.mp hr1; have h2 := Finset.mem_Ico.mp hr2
    have hd1 : (r1 - Rmin) / L = (r2 - Rmin) / L := congrArg Prod.fst heq
    have hm1 : (r1 - Rmin) % L = (r2 - Rmin) % L := congrArg Prod.snd heq
    have hdm1 := Nat.div_add_mod (r1 - Rmin) L
    have hdm2 := Nat.div_add_mod (r2 - Rmin) L
    have hsub : r1 - Rmin = r2 - Rmin := by rw [← hdm1, ← hdm2, hd1, hm1]
    omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have hL0 : 0 < L := by omega
    refine ⟨Rmin + p.1 * L + p.2, Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
    · have : (p.1 + 1) * L ≤ N_grid * L := Nat.mul_le_mul_right L (by omega)
      nlinarith
    · ext
      · dsimp only
        have hsub : Rmin + p.1 * L + p.2 - Rmin = p.2 + L * p.1 := by ring_nf; omega
        rw [hsub, Nat.add_mul_div_left _ _ hL0, Nat.div_eq_of_lt hp.2, zero_add]
      · dsimp only
        have hsub : Rmin + p.1 * L + p.2 - Rmin = p.2 + L * p.1 := by ring_nf; omega
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2]
  · intro r hr
    have hrI := Finset.mem_Ico.mp hr
    dsimp only
    have hdm := Nat.div_add_mod (r - Rmin) L
    rw [mul_comm] at hdm
    congr 1; omega

theorem main : H1 → H2 → H3 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3
  have hev_big : ∀ᶠ m : ℕ in atTop, (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 1000000)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10 ^ 12 : ℝ))
  filter_upwards [eventually_ge_atTop (100 : ℕ), hev_big, h1, h2, h3] with m hm100 hm_big h1m h2m h3m
  intro D hD_lo hD_hi a ha_lo ha_hi k hk_abs h hh_lo hh_hi
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) hD_lo
  have ha_lo_r : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤ (a : ℝ) := by
    have hfl := Nat.lt_floor_add_one (D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)))
    have ha' : ((⌊D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000))⌋₊ + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast ha_lo
    push_cast at ha'
    have h2' : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) ≤
        D / ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : (m : ℝ) ^ ((1 : ℝ) / 10 - 12 / 1000000) * ((m : ℝ) ^ ((1 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 100000)) =
          (m : ℝ) ^ ((3 : ℝ) / 10 - 2 / 1000000) := by
        rw [← mul_assoc, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; norm_num
      linarith
    linarith
  set R0_val : ℝ := (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)
  set RmaxR : ℝ := 2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)
  have hRmaxR_eq : RmaxR = 2 * R0_val := by dsimp only [RmaxR, R0_val]; ring
  set Rmin : ℕ := ⌊(m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ))⌋₊
  set Rmax : ℕ := ⌈2 * (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / D ^ (4 : ℕ)⌉₊
  set L : ℕ := ⌊(m : ℝ) ^ ((23 : ℝ) / 1000)⌋₊
  set N_grid : ℕ := (Rmax + 1 - Rmin) / L
  let alpha1 : ℝ → ℝ := fun r => -((h : ℝ) * (a : ℝ) ^ (2 : ℕ) / 6) * r ^ (-(2 : ℝ))
  let g2 : ℝ → ℝ := fun r =>
    (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))) * r ^ (-(5 : ℝ) / 4)
  let C3 : ℕ → ℤ → ℝ → ℝ := fun q p r =>
    ((q : ℝ) ^ 2 * ((q : ℝ) * (-(5 : ℝ) / 48 * (h : ℝ) * ((m : ℝ) * (a : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4)))) *
      r ^ (-(13 : ℝ) / 4) +
    ((q : ℝ) ^ 2 * ((p : ℝ) * (-(3 : ℝ) / 32 * (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))))) *
      r ^ (-(5 : ℝ) / 4)
  let f : ℕ → ℂ := fun r =>
    Complex.exp (2 * Real.pi * Complex.I *
      ((((h : ℝ) * (((m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (r : ℝ)) ^ ((1 : ℝ) / 4) - (a : ℝ) / 2 +
        ((a : ℝ) ^ (2 : ℕ) / (6 * (r : ℝ))) *
          (Int.fract (2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)) -
            (k : ℝ)))) : ℝ) : ℂ))
  let bad1 : ℕ → Prop := fun r0 =>
    ∃ q ∈ Finset.Icc 1 ⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊,
      ∃ p : ℤ, |(q : ℝ) * alpha1 (r0 : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)
  let bad2 : ℕ → Prop := fun r0 =>
    ∃ k' ∈ Finset.Icc 1 (⌊(m : ℝ) ^ ((4 : ℝ) / 10000) / 12⌋₊ * ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊),
      ∃ z : ℤ, |2 * (k' : ℝ) * g2 (r0 : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(5 : ℝ) / 1000)
  let bad3 : ℕ → Prop := fun r0 =>
    ∃ q ∈ Finset.Icc (⌊(m : ℝ) ^ ((12 : ℝ) / 1000)⌋₊ + 1) ⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊,
      ∃ p ∈ Finset.Icc
        ⌊(q : ℝ) * alpha1 (Rmin : ℝ) - 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)⌋
        ⌈(q : ℝ) * alpha1 (Rmax : ℝ) + 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ)⌉,
        |(q : ℝ) * alpha1 (r0 : ℝ) - (p : ℝ)| ≤ 1 / (⌊(m : ℝ) ^ ((15 : ℝ) / 1000)⌋₊ : ℝ) ∧
        ∃ k'' ∈ Finset.Icc 1 (⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊ * ⌊(m : ℝ) ^ ((2 : ℝ) / 1000)⌋₊),
          ∃ z : ℤ, |6 * (k'' : ℝ) * C3 q p (r0 : ℝ) - (z : ℝ)| ≤ (m : ℝ) ^ (-(55 : ℝ) / 10000)
  have hR0_lo : (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000) ≤ R0_val := by
    dsimp only [R0_val]
    have ha3 : (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) ≤ (a : ℝ) ^ (3 : ℕ) := by
      have h0 := pow_le_pow_left₀ (by positivity) ha_lo_r 3
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hm_pos.le] at h0
      exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans h0
    have hD4 : D ^ (4 : ℕ) ≤ (m : ℝ) ^ ((12 : ℝ) / 10 + 8 / 1000000) := by
      have h0 := pow_le_pow_left₀ hD_pos.le hD_hi 4
      rw [← Real.rpow_natCast ((m : ℝ) ^ _) 4, ← Real.rpow_mul hm_pos.le] at h0
      exact h0.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have hnum : (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) ≤ (m : ℝ) * (a : ℝ) ^ (3 : ℕ) := by
      have h0 := mul_le_mul_of_nonneg_left ha3 hm_pos.le
      have h2' : (m : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10 - 36 / 1000000) = (m : ℝ) ^ ((13 : ℝ) / 10 - 36 / 1000000) := by
        rw [show (13 : ℝ) / 10 - 36 / 1000000 = 1 + ((3 : ℝ) / 10 - 36 / 1000000) by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
      linarith
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hD4
    rw [← Real.rpow_sub hm_pos] at hdiv
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)).trans hdiv
  have hR0_big : (10 ^ 12 : ℝ) ≤ R0_val :=
    (hm_big.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))).trans hR0_lo
  have hRmin_hi : (Rmin : ℝ) ≤ R0_val / 17 := by
    have heq : (m : ℝ) * (a : ℝ) ^ (3 : ℕ) / (17 * D ^ (4 : ℕ)) = R0_val / 17 := by dsimp only [R0_val]; ring
    dsimp only [Rmin]; rw [heq]; exact Nat.floor_le (by positivity)
  have hRmax_lo : 2 * R0_val ≤ (Rmax : ℝ) := by rw [← hRmaxR_eq]; exact Nat.le_ceil RmaxR
  have hRmax_hi : (Rmax : ℝ) ≤ 3 * R0_val := by
    have h0 : (Rmax : ℝ) < RmaxR + 1 := Nat.ceil_lt_add_one (show 0 ≤ RmaxR by positivity)
    rw [hRmaxR_eq] at h0; linarith
  have hRmin_le_Rmax : Rmin ≤ Rmax := by
    have : (Rmin : ℝ) ≤ (Rmax : ℝ) := by linarith
    exact_mod_cast this
  have hL_ge1 : 1 ≤ L := by
    have hbig : (10 ^ 12 : ℝ) ≤ (m : ℝ) ^ ((23 : ℝ) / 1000) :=
      hm_big.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
    have h0 : (1 : ℝ) ≤ (L : ℝ) := by linarith [Nat.lt_floor_add_one ((m : ℝ) ^ ((23 : ℝ) / 1000))]
    exact_mod_cast h0
  have hL_hi : (L : ℝ) ≤ (m : ℝ) ^ ((23 : ℝ) / 1000) := Nat.floor_le (by positivity)
  have hNgrid_L : (N_grid : ℝ) * (L : ℝ) ≤ 2 * RmaxR := by
    have h0 : N_grid * L ≤ Rmax + 1 - Rmin := Nat.div_mul_le_self _ _
    have h2' : ((N_grid * L : ℕ) : ℝ) ≤ ((Rmax + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N_grid * L ≤ Rmax + 1)
    push_cast at h2'; linarith [hRmax_hi, hRmaxR_eq, hR0_big]
  have hsum_eq : ∑ r ∈ Finset.Icc Rmin Rmax, f r =
      (∑ i ∈ Finset.range N_grid, ∑ t ∈ Finset.range L, f (Rmin + i * L + t)) +
      ∑ r ∈ Finset.Ico (Rmin + N_grid * L) (Rmax + 1), f r :=
    sum_Icc_block_split f Rmin Rmax L hL_ge1 hRmin_le_Rmax
  change ‖∑ r ∈ Finset.Icc Rmin Rmax, f r‖ ≤ RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000))
  rw [hsum_eq]
  have htri := norm_add_le
    (∑ i ∈ Finset.range N_grid, ∑ t ∈ Finset.range L, f (Rmin + i * L + t))
    (∑ r ∈ Finset.Ico (Rmin + N_grid * L) (Rmax + 1), f r)
  have htail : ‖∑ r ∈ Finset.Ico (Rmin + N_grid * L) (Rmax + 1), f r‖ ≤
      (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have h0 : ‖∑ r ∈ Finset.Ico (Rmin + N_grid * L) (Rmax + 1), f r‖ ≤
        ((Finset.Ico (Rmin + N_grid * L) (Rmax + 1)).card : ℝ) := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      calc ∑ r ∈ Finset.Ico (Rmin + N_grid * L) (Rmax + 1), ‖f r‖
          = ∑ _r ∈ Finset.Ico (Rmin + N_grid * L) (Rmax + 1), (1 : ℝ) :=
            Finset.sum_congr rfl fun _ _ => norm_exp_two_pi_I _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_lt : (Finset.Ico (Rmin + N_grid * L) (Rmax + 1)).card ≤ L := by
      rw [Nat.card_Ico]
      have hdm := Nat.div_add_mod (Rmax + 1 - Rmin) L
      have hmod := Nat.mod_lt (Rmax + 1 - Rmin) (by omega : 0 < L)
      have hmul : N_grid * L + (Rmax + 1 - Rmin) % L = Rmax + 1 - Rmin := by
        dsimp only [N_grid]; rw [mul_comm]; exact hdm
      omega
    have hcard_r : ((Finset.Ico (Rmin + N_grid * L) (Rmax + 1)).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcard_lt
    have hL_le : (L : ℝ) ≤ (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
      have h10 : 10 * (m : ℝ) ^ ((23 : ℝ) / 1000) ≤ (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000 + (-((1 : ℝ) / 5000))) := by
        calc 10 * (m : ℝ) ^ ((23 : ℝ) / 1000)
            ≤ (m : ℝ) ^ ((1 : ℝ) / 1000000) * (m : ℝ) ^ ((23 : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_right ((by norm_num : (10 : ℝ) ≤ 10 ^ 12).trans hm_big) (by positivity)
          _ = (m : ℝ) ^ ((1 : ℝ) / 1000000 + 23 / 1000) := by rw [← Real.rpow_add hm_pos]
          _ ≤ (m : ℝ) ^ ((1 : ℝ) / 10 - 44 / 1000000 + (-((1 : ℝ) / 5000))) :=
              Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      rw [Real.rpow_add hm_pos] at h10
      have hR_le := mul_le_mul_of_nonneg_right hR0_lo (by positivity : 0 ≤ (m : ℝ) ^ (-((1 : ℝ) / 5000)))
      rw [hRmaxR_eq]; linarith
    linarith
  set B12 : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) => bad1 (Rmin + i * L) ∨ bad2 (Rmin + i * L))
  set B3 : Finset ℕ := (Finset.range N_grid).filter (fun (i : ℕ) => bad3 (Rmin + i * L))
  have hB12_card : (B12.card : ℝ) * (L : ℝ) ≤ (2 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have hset : (B12 : Set ℕ) = {i : ℕ | i < N_grid ∧ (bad1 (Rmin + i * L) ∨ bad2 (Rmin + i * L))} := by
      ext i; simp only [B12, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq]
    have hnc : B12.card = Set.ncard {i : ℕ | i < N_grid ∧ (bad1 (Rmin + i * L) ∨ bad2 (Rmin + i * L))} := by
      rw [← hset, Set.ncard_coe_finset]
    rw [hnc]
    exact h2m D hD_lo hD_hi a ha_lo ha_hi h hh_lo hh_hi
  have hB3_card : (B3.card : ℝ) * (L : ℝ) ≤ (1 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    have hset : (B3 : Set ℕ) = {i : ℕ | i < N_grid ∧ bad3 (Rmin + i * L)} := by
      ext i; simp only [B3, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq]
    have hnc : B3.card = Set.ncard {i : ℕ | i < N_grid ∧ bad3 (Rmin + i * L)} := by
      rw [← hset, Set.ncard_coe_finset]
    rw [hnc]
    exact h3m D hD_lo hD_hi a ha_lo ha_hi h hh_lo hh_hi
  have hblocks : ‖∑ i ∈ Finset.range N_grid, ∑ t ∈ Finset.range L, f (Rmin + i * L + t)‖ ≤
      (5 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
    refine (norm_sum_le _ _).trans ?_
    have hi_le : ∀ i ∈ Finset.range N_grid,
        ‖∑ t ∈ Finset.range L, f (Rmin + i * L + t)‖ ≤
          (1 : ℝ) / 10 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) +
          (if i ∈ B12 then (L : ℝ) else 0) + (if i ∈ B3 then (L : ℝ) else 0) := by
      intro i hi
      have htriv : ‖∑ t ∈ Finset.range L, f (Rmin + i * L + t)‖ ≤ (L : ℝ) := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        calc ∑ t ∈ Finset.range L, ‖f (Rmin + i * L + t)‖
            = ∑ _t ∈ Finset.range L, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_exp_two_pi_I _
          _ = (L : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hnn0 : 0 ≤ (1 : ℝ) / 10 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by positivity
      have hnnL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      by_cases hb12 : i ∈ B12
      · rw [if_pos hb12]; split_ifs <;> linarith
      · rw [if_neg hb12]
        by_cases hb3 : i ∈ B3
        · rw [if_pos hb3]; linarith
        · rw [if_neg hb3, add_zero, add_zero]
          have hnb1 : ¬ bad1 (Rmin + i * L) := fun hbad =>
            hb12 (Finset.mem_filter.mpr ⟨hi, Or.inl hbad⟩)
          have hnb2 : ¬ bad2 (Rmin + i * L) := fun hbad =>
            hb12 (Finset.mem_filter.mpr ⟨hi, Or.inr hbad⟩)
          have hnb3 : ¬ bad3 (Rmin + i * L) := fun hbad =>
            hb3 (Finset.mem_filter.mpr ⟨hi, hbad⟩)
          exact h1m D hD_lo hD_hi a ha_lo ha_hi k hk_abs h hh_lo hh_hi i (Finset.mem_range.mp hi) hnb1 hnb2 hnb3
    calc ∑ i ∈ Finset.range N_grid, _
        ≤ ∑ i ∈ Finset.range N_grid,
            ((1 : ℝ) / 10 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000)) +
              (if i ∈ B12 then (L : ℝ) else 0) + (if i ∈ B3 then (L : ℝ) else 0)) := Finset.sum_le_sum hi_le
      _ = (N_grid : ℝ) * ((1 : ℝ) / 10 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000))) +
          (B12.card : ℝ) * (L : ℝ) + (B3.card : ℝ) * (L : ℝ) := by
          simp_rw [Finset.sum_add_distrib]
          have h0 : ∑ _i ∈ Finset.range N_grid, ((1 : ℝ) / 10 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000))) =
              (N_grid : ℝ) * ((1 : ℝ) / 10 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h1' : ∑ i ∈ Finset.range N_grid, (if i ∈ B12 then (L : ℝ) else 0) = (B12.card : ℝ) * (L : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
          have h2' : ∑ i ∈ Finset.range N_grid, (if i ∈ B3 then (L : ℝ) else 0) = (B3.card : ℝ) * (L : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
          rw [h0, h1', h2']
      _ ≤ (5 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
          have hNL_m : (N_grid : ℝ) * ((1 : ℝ) / 10 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000))) ≤
              (2 : ℝ) / 10 * RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by
            have heq : (N_grid : ℝ) * ((1 : ℝ) / 10 * (L : ℝ) * (m : ℝ) ^ (-((1 : ℝ) / 5000))) =
                ((N_grid : ℝ) * (L : ℝ)) * ((1 : ℝ) / 10 * (m : ℝ) ^ (-((1 : ℝ) / 5000))) := by ring
            rw [heq]
            have := mul_le_mul_of_nonneg_right hNgrid_L (by positivity : 0 ≤ (1 : ℝ) / 10 * (m : ℝ) ^ (-((1 : ℝ) / 5000)))
            linarith
          linarith
  have hRmaxR_nn : 0 ≤ RmaxR * (m : ℝ) ^ (-((1 : ℝ) / 5000)) := by positivity
  linarith

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
