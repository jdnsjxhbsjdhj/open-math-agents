import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open Filter Finset Matrix
open scoped BigOperators Topology Classical

def H1 : Prop := ∀ H : ℕ, 1 ≤ H → (∫ A in (-((H : ℝ) / 4) ^ (1 / 3 : ℝ))..(0 : ℝ),
    2 * ((-4 * A ^ 3) / 27) ^ (1 / 2 : ℝ)) =
      (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) * ((H : ℝ) ^ (5 / 6 : ℝ))

def H2 : Prop := ∀ N : ℕ, 1 ≤ (((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
    ∏ p ∈ Nat.primesBelow N,
      ((Nat.card (SpecialLinearGroup (Fin 5) (ZMod p) ×
        SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ)))

/-- Unweighted lattice count in a residue class, using the unreduced area as an upper bound. -/
def H3 : Prop :=
  ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B) (ε : ℝ),
    0 < ε → ∀ᶠ H : ℕ in atTop,
      (({E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
    (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b}).ncard : ℝ) / ((H : ℝ) ^ (5 / 6 : ℝ)) ≤
        ((1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ))) / ((Q_A : ℝ) * (Q_B : ℝ)) + ε

/-- Upper bound from the mean of nonidentity 5-Selmer elements in the congruence family. -/
def H4 : Prop :=
  let F := Fin 5; let M R := Matrix F F R; let G5 R [CommRing R] := GL F R × GL F R
  let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
  let act R [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let rel u v := ∃ g : G5 ℚ, d1 g ∧ act ℚ g u = v
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0 (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1, e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let sol (K : Type) [Field K] [CharZero K] (v : F → M ℚ) := ∃ x : F → K, x ≠ 0 ∧ (∑ i, x i • (v i).map (Rat.castHom K)).rank ≤ 2
  let orbs a b : Set (Quot rel) :=
    { O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -(v i)) ∧
      (∃ g : G5 ℂ, d1 g ∧ act ℂ g (fun i => (v0 a b i).map (Rat.castHom ℂ)) = fun i => (v i).map (Rat.castHom ℂ)) ∧
      ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ (p : ℕ) [Fact p.Prime], sol (Padic p) v }
  ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B) (ε : ℝ),
    0 < ε → ∀ᶠ H : ℕ in atTop,
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
    (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b}, ((orbs E.1.A E.1.B).ncard : ℝ)) / ((H : ℝ) ^ (5 / 6 : ℝ)) ≤
        5 * ((({E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
    (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b}).ncard : ℝ) / ((H : ℝ) ^ (5 / 6 : ℝ))) + ε

theorem main : H1 → H2 → H3 → H4 → OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1.H4 := by
  intro hvol hsieve hcount hmean
  let scale (H : ℕ) : ℝ := (H : ℝ) ^ (5 / 6 : ℝ)
  let volume (H : ℕ) : ℝ :=
  ∫ A in (-((H : ℝ) / 4) ^ (1 / 3 : ℝ))..(0 : ℝ),
    2 * ((-4 * A ^ 3) / 27) ^ (1 / 2 : ℝ)
  let volumeConst : ℝ := (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ))
  let sieveFactor (N : ℕ) : ℝ :=
  (((riemannZeta 2).re * (riemannZeta 3).re * (riemannZeta 4).re * (riemannZeta 5).re) ^ 2 *
    ∏ p ∈ Nat.primesBelow N,
      ((Nat.card (SpecialLinearGroup (Fin 5) (ZMod p) ×
        SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) / (p : ℝ) ^ (48 : ℕ)))
  let slice {Q_A Q_B : ℕ} (a : ZMod Q_A) (b : ZMod Q_B) (H : ℕ) : Set RatEllipticCurve :=
  {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
    (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b}
  let F := Fin 5; let M R := Matrix F F R; let G5 R [CommRing R] := GL F R × GL F R
  let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
  let act R [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let rel u v := ∃ g : G5 ℚ, d1 g ∧ act ℚ g u = v
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0 (a b : ℤ) := ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1, e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let sol (K : Type) [Field K] [CharZero K] (v : F → M ℚ) := ∃ x : F → K, x ≠ 0 ∧ (∑ i, x i • (v i).map (Rat.castHom K)).rank ≤ 2
  let orbs a b : Set (Quot rel) :=
    { O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -(v i)) ∧
      (∃ g : G5 ℂ, d1 g ∧ act ℂ g (fun i => (v0 a b i).map (Rat.castHom ℂ)) = fun i => (v i).map (Rat.castHom ℂ)) ∧
      ¬ rel (v0 a b) v ∧ sol ℝ v ∧ ∀ (p : ℕ) [Fact p.Prime], sol (Padic p) v }
  change ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B)
    (N : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ H : ℕ in atTop,
      (∑ᶠ E : slice a b H, ((orbs E.1.A E.1.B).ncard : ℝ)) / scale H ≤
        5 * (volume H / scale H) / ((Q_A : ℝ) * (Q_B : ℝ)) * sieveFactor N + ε
  intro Q_A Q_B hA hB a b N ε hε
  filter_upwards [hcount Q_A Q_B hA hB a b (ε / 10) (by positivity),
    hmean Q_A Q_B hA hB a b (ε / 2) (by positivity),
    eventually_ge_atTop (1 : ℕ)] with H hcnt hmn hH
  have hd : scale H ≠ 0 := by
    have hpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    exact (Real.rpow_pos_of_pos hpos _).ne'
  have hv : volume H / scale H = volumeConst := by
    have hhvol : volume H = volumeConst * scale H := hvol H hH
    rw [hhvol, mul_div_cancel_right₀ _ hd]
  have hc : 0 ≤ 5 * volumeConst / ((Q_A : ℝ) * (Q_B : ℝ)) := by
    unfold volumeConst
    positivity
  have hs := mul_le_mul_of_nonneg_left (hsieve N) hc
  rw [mul_one] at hs
  rw [hv]
  change ((slice a b H).ncard : ℝ) / scale H ≤
    volumeConst / ((Q_A : ℝ) * (Q_B : ℝ)) + ε / 10 at hcnt
  change (∑ᶠ E : slice a b H, ((orbs E.1.A E.1.B).ncard : ℝ)) / scale H ≤
    5 * (((slice a b H).ncard : ℝ) / scale H) + ε / 2 at hmn
  change 5 * volumeConst / ((Q_A : ℝ) * (Q_B : ℝ)) ≤
    5 * volumeConst / ((Q_A : ℝ) * (Q_B : ℝ)) * sieveFactor N at hs
  rw [mul_div_assoc] at hs ⊢
  linarith only [hcnt, hmn, hs]

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1
