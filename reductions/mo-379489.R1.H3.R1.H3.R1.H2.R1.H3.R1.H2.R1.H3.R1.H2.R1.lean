import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
Reduction of mo-379489.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2 (two-scale sticky
upgrade from alpha-planiness at scale delta to strict planiness at scale rho = delta^(1/N0))
into three modular components:
- H1: local anisotropic rescaling volume lower bound inside a single rho-tube;
- H2: extraction of a measurable plany normal field and a rho-separated, heavy,
  multi-scale sticky subfamily Q of rho-tubes covering T;
- H3: dyadic (K, lambda) grid pigeonholing on Q and two-case closure via strict planiness
  or the inductive bound at scale rho.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

/-- Local anisotropic rescaling volume bound inside a single `ρ`-tube. -/
def H1 : Prop :=
  let S := Space 3; let P := Direction 3 × S; let e := ENNReal.ofReal
  let tb (r : ℝ) (p : P) := {x : S | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ r}
  let NC (δ η : ℝ) (T : Finset P) (V : Set S) := MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : S) ↑q.1 ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧ (∀ (U : S ≃ₗᵢ[ℝ] S) x₀ (a b c : ℝ), 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card) ∧
    (∀ p ∈ T, e (δ ^ η * δ ^ 2) ≤ volume (tb δ p ∩ V))
  let FS (m : ℕ) (σ δ : ℝ) (T : Finset P) := ∀ k ∈ Finset.Ioo 0 m, ∃ Q : Finset P,
    (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧ ∀ p ∈ T, ∃ q ∈ Q, tb δ p ⊆ tb (δ ^ ((k : ℝ) / m)) q
  ∀ {δ ρ η η₁ σ₁ ε' C₁ M θ : ℝ} {m₁ : ℕ}, 0 < δ → 0 < ρ → ρ ≤ 1 / 4 → δ / (4 * ρ) ≤ 1 / 2 →
    0 < η → 0 < η₁ → 0 < σ₁ → 0 < C₁ → 0 < M → 0 < θ →
    (∀ T' V', NC (δ / (4 * ρ)) η₁ T' V' → FS m₁ σ₁ (δ / (4 * ρ)) T' → e (C₁ * (δ / (4 * ρ)) ^ ε') ≤ volume V') →
    ∀ T V q Tq Sq, NC δ η T V → MeasurableSet Sq → Tq ⊆ T → (∀ p ∈ Tq, tb δ p ⊆ tb (ρ / 4) q) →
    M ≤ Tq.card → e (θ * Tq.card * δ ^ 2) ≤ ∑ p ∈ Tq, volume (tb δ p ∩ Sq) →
    (∀ j ∈ Finset.Ioo 0 m₁, ∃ (r : ℝ) (Uj : Finset P), 0 < r ∧ r ≤ ρ / 16 ∧ δ / (4 * ρ) + 75 * r / (4 * ρ) ≤ (δ / (4 * ρ)) ^ ((j : ℝ) / m₁) ∧
      (Uj.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-σ₁) / ((δ / (4 * ρ)) ^ ((j : ℝ) / m₁)) ^ 2 ∧ ∀ p ∈ Tq, ∃ u ∈ Uj, tb δ p ⊆ tb r u) →
    4608 * δ ^ (-2 * η) * (16 / θ) * (512 * δ ^ (-η) * ρ ^ 2 * T.card / M) ≤ (δ / (4 * ρ)) ^ (-η₁) →
    δ ^ (-2 * η) ≤ (δ / (4 * ρ)) ^ (-η₁) → (δ / (4 * ρ)) ^ η₁ * (δ / (4 * ρ)) ^ 2 ≤ θ / 2 * δ ^ 2 / (64 * ρ ^ 2) →
    e (C₁ * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') ≤ volume Sq

/-- Extraction of a measurable plany normal field and a `ρ`-separated, heavy,
multi-scale sticky subfamily `Q ⊆ T` of `ρ`-tubes. -/
def H2 : Prop :=
  open Classical in
  let S := Space 3; let P := Direction 3 × S; let e := ENNReal.ofReal
  let tb (r:ℝ) (p:P) := {x:S | ∃ t ∈ Icc (0:ℝ) 1, dist x (p.2+t•↑p.1) ≤ r}
  let sep (r:ℝ) (Q:Finset P) := ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → r ≤ dist (a.1:S) ↑b.1 ∨ r ≤ dist a.2 b.2
  let NC (δ η:ℝ) (T:Finset P) (V:Set S) := MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧ sep δ T ∧
    (T.card:ℝ) ≤ δ^(-η)/δ^2 ∧ (∀ (U:S≃ₗᵢ[ℝ]S) x₀ (a b c:ℝ), 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ (fun z => U z+x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card:ℝ) ≤ δ^(-η)*(a*b*c)*T.card) ∧ (∀ p ∈ T, e (δ^η*δ^2) ≤ volume (tb δ p ∩ V))
  let FS (m:ℕ) (σ δ:ℝ) (T:Finset P) := ∀ k ∈ Finset.Ioo 0 m, ∃ Q:Finset P,
    (Q.card:ℝ) ≤ δ^(-σ)/(δ^((k:ℝ)/m))^2 ∧ ∀ p ∈ T, ∃ q ∈ Q, tb δ p ⊆ tb (δ^((k:ℝ)/m)) q
  ∀ (m₁ m₂ N₀ L:ℕ), 2 ≤ m₁ → 2 ≤ m₂ → 5 ≤ N₀ → 2 ≤ L → ∀ (σ σ₁ σ₂ η:ℝ), 0 < σ → 0 < σ₁ → 0 < σ₂ → 0 < η →
  2*η+σ+2/((L:ℝ)*N₀*m₁) < σ₁*(1-1/N₀) → (N₀:ℝ)*(σ+2/((L:ℝ)*N₀*m₂)) < σ₂ →
  ∃ δ₀ > (0:ℝ), ∀ δ > 0, δ ≤ δ₀ → let ρ := δ^((1:ℝ)/N₀); let d := δ/(4*ρ); let c := δ^(-σ)/(δ^(((L:ℝ)+1)/((L:ℝ)*N₀)))^2
  ∀ T V, NC δ η T V → FS (L*N₀*m₁*m₂) σ δ T →
  e (T.card*(δ^η*δ^2)/2) ≤ ∫⁻ x in {x ∈ V | ∃ n:Direction 3, (T.filter fun p => x ∈ tb δ p).card ≤
    8*(T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1:S), ↑n⟫| ≤ ρ).card}, ∑ p ∈ T, (tb δ p).indicator 1 x →
  ∃ (n:S→Direction 3), ∃ Q Tof, Measurable n ∧ Q ⊆ T ∧ sep ρ Q ∧ (Q.card:ℝ) ≤ c ∧ (∀ q ∈ Q, Tof q ⊆ T) ∧
  PairwiseDisjoint (Q:Set P) Tof ∧ (∀ q ∈ Q, ∀ p ∈ Tof q, tb δ p ⊆ tb (ρ/4) q) ∧
  (∀ q ∈ Q, (T.card:ℝ)*δ^η/(49e12*c) ≤ (Tof q).card) ∧
  (∀ q ∈ Q, ∀ j ∈ Finset.Ioo 0 m₁, ∃ (r:ℝ) (Uj:Finset P), 0 < r ∧ r ≤ ρ/16 ∧ d+75*r/(4*ρ) ≤ d^((j:ℝ)/m₁) ∧
    (Uj.card:ℝ) ≤ d^(-σ₁)/(d^((j:ℝ)/m₁))^2 ∧ ∀ p ∈ Tof q, ∃ u ∈ Uj, tb δ p ⊆ tb r u) ∧
  FS m₂ σ₂ ρ Q ∧ e (T.card*(δ^η*δ^2)/3e12) ≤
    ∑ q ∈ Q, ∫⁻ x in V, ∑ p ∈ Tof q, if |⟪(p.1:S), ↑(n x)⟫| ≤ ρ then (tb δ p).indicator 1 x else 0

/-- Dyadic `(K, λ)` grid pigeonholing on `Q` and two-case closure via `hstrict` or `habove`. -/
def H3 : Prop :=
  open Classical in
  let S := Space 3; let P := Direction 3 × S; let e := ENNReal.ofReal
  let tb (r:ℝ) (p:P) := {x:S | ∃ t ∈ Icc (0:ℝ) 1, dist x (p.2+t•↑p.1) ≤ r}
  let sep (r:ℝ) (Q:Finset P) := ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → r ≤ dist (a.1:S) ↑b.1 ∨ r ≤ dist a.2 b.2
  let NC (δ η:ℝ) (T:Finset P) (V:Set S) := MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧ sep δ T ∧
    (T.card:ℝ) ≤ δ^(-η)/δ^2 ∧ (∀ (U:S≃ₗᵢ[ℝ]S) x₀ (a b c:ℝ), 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ (fun z => U z+x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card:ℝ) ≤ δ^(-η)*(a*b*c)*T.card) ∧ (∀ p ∈ T, e (δ^η*δ^2) ≤ volume (tb δ p ∩ V))
  let SP (δ η:ℝ) (T:Finset P) (V:Set S) := ∃ n:S → Direction 3, Measurable n ∧
    e (T.card*(δ^η*δ^2)) ≤ ∫⁻ x in V, ∑ p ∈ T, if |⟪(p.1:S), ↑(n x)⟫| ≤ δ^(1-η) then (tb δ p).indicator 1 x else 0
  ∀ (ε₂ ε' ε'' η η₁ η₂ μ C:ℝ) (N₀:ℕ), 0 < ε₂ → 0 < ε' → 0 < ε'' → 0 < η → 0 < η₁ → 0 < η₂ → 0 < μ → 0 < C → 5 ≤ N₀ →
  (1-1/(N₀:ℝ))*ε'+1/N₀*ε₂ < ε'' → ε'+2*η-η₂/(2*N₀) < ε'' →
  (N₀:ℝ)*(10*η+3*μ) < min η₁ η₂ → (N₀:ℝ)*(2*η+μ) < η₂/4 →
  ∃ δ₀ > (0:ℝ), ∀ δ > 0, δ ≤ δ₀ → let ρ := δ^((1:ℝ)/N₀); let c := δ^(-μ)/ρ^2
  ∀ T V (n:S→Direction 3) Q Tof, NC δ η T V → Measurable n → Q ⊆ T → sep ρ Q → (Q.card:ℝ) ≤ c →
  (∀ q ∈ Q, Tof q ⊆ T) → PairwiseDisjoint (Q:Set P) Tof → (∀ q ∈ Q, ∀ p ∈ Tof q, tb δ p ⊆ tb (ρ/4) q) →
  (∀ q ∈ Q, (T.card:ℝ)*δ^η/(49e12*c) ≤ (Tof q).card) →
  (∀ q ∈ Q, ∀ Sq, MeasurableSet Sq → e (δ^(3*η+2*μ)*(Tof q).card*δ^2) ≤ ∑ p ∈ Tof q, volume (tb δ p ∩ Sq) →
    e (C*64*ρ^2*(δ/(4*ρ))^ε') ≤ volume Sq) →
  (∀ Q' ⊆ Q, ∀ W, NC ρ η₁ Q' W → e (C*ρ^ε') ≤ volume W) →
  (∀ Q' ⊆ Q, ∀ W, NC ρ η₂ Q' W → SP ρ η₂ Q' W → e (C*ρ^ε₂) ≤ volume W) →
  e (T.card*(δ^η*δ^2)/3e12) ≤
    (∑ q ∈ Q, ∫⁻ x in V, ∑ p ∈ Tof q, if |⟪(p.1:S), ↑(n x)⟫| ≤ ρ then (tb δ p).indicator 1 x else 0) →
  e (δ^ε'') ≤ volume V

lemma exists_rpow_le_one {K α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → K * δ ^ α ≤ 1 := by
  let δ₀ : ℝ := min (1 / 2 : ℝ) ((1 / (K + 1)) ^ (1 / α))
  refine ⟨δ₀, lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro δ hδpos hδle
  have hle : δ ≤ (1 / (K + 1)) ^ (1 / α) := hδle.trans (min_le_right _ _)
  have hpow : δ ^ α ≤ 1 / (K + 1) := by
    calc δ ^ α ≤ ((1 / (K + 1)) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδpos.le hle hα.le
      _ = (1 / (K + 1)) ^ ((1 / α) * α) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (1 / (K + 1)) ^ (1 : ℝ) := by congr 1; field_simp [hα.ne']
      _ = 1 / (K + 1) := Real.rpow_one _
  calc K * δ ^ α ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = K / (K + 1) := by ring
    _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)

lemma cwa_alg_simp {δ ρ η μ Tcard : ℝ} (hδpos : 0 < δ) (hρpos : 0 < ρ) (hTpos : 0 < Tcard) :
    4608 * δ ^ (-2 * η) * (16 / δ ^ (3 * η + 2 * μ)) *
      (512 * δ ^ (-η) * ρ ^ 2 * Tcard / (Tcard * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2)))) =
      (4608 * 16 * 512 * 49e12) * δ ^ (-(7 * η + 3 * μ)) := by
  have hinv1 : δ ^ (-2 * η) = (δ ^ (2 * η))⁻¹ := by
    rw [show (-2 * η : ℝ) = -(2 * η) by ring]; exact Real.rpow_neg hδpos.le _
  have hinv2 : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le _
  have hinv3 : δ ^ (-μ) = (δ ^ μ)⁻¹ := Real.rpow_neg hδpos.le _
  have hinv4 : δ ^ (-(7 * η + 3 * μ)) = (δ ^ (7 * η + 3 * μ))⁻¹ := Real.rpow_neg hδpos.le _
  have hprod : δ ^ (7 * η + 3 * μ) =
      δ ^ (2 * η) * δ ^ (3 * η + 2 * μ) * δ ^ η * δ ^ η * δ ^ μ := by
    rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos,
      ← Real.rpow_add hδpos]; congr 1; ring
  rw [hinv1, hinv2, hinv3, hinv4, hprod]
  have hp1 : δ ^ (2 * η) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
  have hp2 : δ ^ (3 * η + 2 * μ) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
  have hp3 : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
  have hp4 : δ ^ μ ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
  field_simp [hTpos.ne', hρpos.ne', hp1, hp2, hp3, hp4]

lemma param_ineqs {ε ε₂ η₁ η₂ σ₁ σ₂ : ℝ} {m₁ m₂ N₀ : ℕ}
    (_hεpos : 0 < ε) (hε₂pos : 0 < ε₂) (hε₂lt : ε₂ < ε)
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hN₀ : 5 ≤ N₀)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    let Δ : ℝ := min (ε - ε₂) (η₂ / 2)
    let ε' : ℝ := ε + Δ / (4 * (N₀ : ℝ))
    let ε'' : ℝ := ε - Δ / (4 * (N₀ : ℝ))
    let M₂ : ℕ := m₁ * m₂
    let σ_min : ℝ := min σ₁ σ₂
    let θ : ℝ := min (min η₁ η₂) (min σ_min Δ) / (100 * (N₀ : ℝ))
    let L : ℕ := max 2 (Nat.ceil (10 / θ) + 1)
    let σ : ℝ := θ / 10
    let η : ℝ := θ / 100
    let γ : ℝ := 1 / ((L : ℝ) * N₀)
    let μ : ℝ := σ + 2 * γ
    0 < ε' ∧ ε < ε' ∧ 0 < ε'' ∧ ε'' < ε ∧ 2 ≤ M₂ ∧ 0 < σ_min ∧ 2 ≤ L ∧
    0 < σ ∧ 0 < η ∧ 0 < μ ∧ (4 / 5 : ℝ) ≤ 1 - 1 / (N₀ : ℝ) ∧
    2 * η + σ + 2 / ((L : ℝ) * N₀ * m₁) < σ₁ * (1 - 1 / (N₀ : ℝ)) ∧
    (N₀ : ℝ) * (σ + 2 / ((L : ℝ) * N₀ * M₂)) < σ_min ∧
    (1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂ < ε'' ∧
    ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)) < ε'' ∧
    10 * η + 3 * μ < η₁ * (1 - 1 / (N₀ : ℝ)) ∧
    (N₀ : ℝ) * (10 * η + 3 * μ) < min η₁ η₂ ∧
    (N₀ : ℝ) * (2 * η + μ) < η₂ / 4 := by
  intro Δ ε' ε'' M₂ σ_min θ L σ η γ μ
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hN₀_ge5r : (5 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hΔ_pos : 0 < Δ := lt_min (by linarith) (by linarith)
  have hΔ_le_eps : Δ ≤ ε - ε₂ := min_le_left _ _
  have hΔ_le_eta : Δ ≤ η₂ / 2 := min_le_right _ _
  have hε'_gt : ε < ε' := by
    dsimp [ε']
    have : 0 < Δ / (4 * (N₀ : ℝ)) := by positivity
    linarith
  have hε'_pos : 0 < ε' := by linarith
  have hε''_pos : 0 < ε'' := by
    dsimp [ε'']
    have h1 : Δ / (4 * (N₀ : ℝ)) ≤ Δ / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hε''_lt : ε'' < ε := by
    dsimp [ε'']
    have : 0 < Δ / (4 * (N₀ : ℝ)) := by positivity
    linarith
  have hM₂_ge2 : 2 ≤ M₂ := by
    dsimp [M₂]; have : 2 * 2 ≤ m₁ * m₂ := Nat.mul_le_mul hm₁ hm₂; omega
  have hσ_min_pos : 0 < σ_min := lt_min hσ₁ hσ₂
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    have hmin : 0 < min (min η₁ η₂) (min σ_min Δ) := lt_min (lt_min hη₁ hη₂) (lt_min hσ_min_pos hΔ_pos)
    positivity
  have hθ_le_η₁ : θ * (100 * (N₀ : ℝ)) ≤ η₁ := by
    dsimp [θ]; rw [div_mul_cancel₀ _ (by positivity)]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hθ_le_η₂ : θ * (100 * (N₀ : ℝ)) ≤ η₂ := by
    dsimp [θ]; rw [div_mul_cancel₀ _ (by positivity)]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hθ_le_σmin : θ * (100 * (N₀ : ℝ)) ≤ σ_min := by
    dsimp [θ]; rw [div_mul_cancel₀ _ (by positivity)]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hθ_le_σ₁ : θ * (100 * (N₀ : ℝ)) ≤ σ₁ := hθ_le_σmin.trans (min_le_left _ _)
  have hθ_le_Δ : θ * (100 * (N₀ : ℝ)) ≤ Δ := by
    dsimp [θ]; rw [div_mul_cancel₀ _ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_gt : 10 / θ < (L : ℝ) := by
    have h1 : (Nat.ceil (10 / θ) + 1 : ℕ) ≤ L := le_max_right _ _
    have h2 : (Nat.ceil (10 / θ) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (10 / θ)]
  have hinvL : 1 / (L : ℝ) < θ / 10 := by
    rw [div_lt_div_iff₀ hL_pos (by norm_num)]
    have hmul := mul_lt_mul_of_pos_right hL_gt hθ_pos
    rw [div_mul_cancel₀ 10 hθ_pos.ne'] at hmul; linarith
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hm₁_ge2 : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
  have hM₂_ge2r : (2 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂_ge2
  have hN45 : (4 / 5 : ℝ) ≤ 1 - 1 / (N₀ : ℝ) := by
    have : 1 / (N₀ : ℝ) ≤ 1 / 5 := by rw [div_le_div_iff₀ hN₀_pos (by norm_num)]; linarith
    linarith
  have hθ5 : 5 * θ ≤ θ * (N₀ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hN₀_ge5r hθ_pos.le; linarith
  have h2_1 : 2 * η + σ + 2 / ((L : ℝ) * N₀ * m₁) < σ₁ * (1 - 1 / (N₀ : ℝ)) := by
    have hterm : 2 / ((L : ℝ) * N₀ * m₁) ≤ 1 / (L : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have hNm : (2 : ℝ) ≤ (N₀ : ℝ) * (m₁ : ℝ) := by
        calc (2 : ℝ) ≤ 5 * 2 := by norm_num
          _ ≤ (N₀ : ℝ) * (m₁ : ℝ) := mul_le_mul hN₀_ge5r hm₁_ge2 (by norm_num) (by positivity)
      have := mul_le_mul_of_nonneg_left hNm hL_pos.le
      linarith
    have hσ₁_lb : 500 * θ ≤ σ₁ := by linarith [hθ5, hθ_le_σ₁]
    have hrhs : 400 * θ ≤ σ₁ * (1 - 1 / (N₀ : ℝ)) := by
      have := mul_le_mul hσ₁_lb hN45 (by norm_num) hσ₁.le; linarith
    dsimp [η, σ]; linarith
  have h2_2 : (N₀ : ℝ) * (σ + 2 / ((L : ℝ) * N₀ * M₂)) < σ_min := by
    have hterm : (N₀ : ℝ) * (2 / ((L : ℝ) * N₀ * M₂)) ≤ 1 / (L : ℝ) := by
      rw [show (N₀ : ℝ) * (2 / ((L : ℝ) * N₀ * M₂)) = 2 / ((L : ℝ) * M₂) by field_simp [hN₀_pos.ne']]
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have := mul_le_mul_of_nonneg_left hM₂_ge2r hL_pos.le; linarith
    have hmul : (N₀ : ℝ) * (σ + 2 / ((L : ℝ) * N₀ * M₂)) =
        (N₀ : ℝ) * σ + (N₀ : ℝ) * (2 / ((L : ℝ) * N₀ * M₂)) := by ring
    rw [hmul]
    have h1 : (N₀ : ℝ) * σ = θ * (100 * (N₀ : ℝ)) / 1000 := by dsimp [σ]; ring
    have hσm_lb : 500 * θ ≤ σ_min := by linarith [hθ5, hθ_le_σmin]
    linarith [hθ_le_σmin, hinvL, hterm, h1, hσm_lb]
  have h3_1 : (1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂ < ε'' := by
    dsimp [ε', ε'']
    have h1 : (1 - 1 / (N₀ : ℝ)) * (ε + Δ / (4 * (N₀ : ℝ))) + 1 / (N₀ : ℝ) * ε₂ =
        ε - (ε - ε₂) / (N₀ : ℝ) + Δ / (4 * (N₀ : ℝ)) - Δ / (4 * (N₀ : ℝ) ^ 2) := by
      field_simp [hN₀_pos.ne']; ring
    rw [h1]
    have h2 : Δ / (N₀ : ℝ) ≤ (ε - ε₂) / (N₀ : ℝ) := div_le_div_of_nonneg_right hΔ_le_eps hN₀_pos.le
    have h3 : 0 < Δ / (4 * (N₀ : ℝ) ^ 2) := by positivity
    have h4 : 0 < Δ / (2 * (N₀ : ℝ)) := by positivity
    have h5 : Δ / (4 * (N₀ : ℝ)) + Δ / (4 * (N₀ : ℝ)) = Δ / (2 * (N₀ : ℝ)) := by ring
    have h6 : Δ / (2 * (N₀ : ℝ)) + Δ / (2 * (N₀ : ℝ)) = Δ / (N₀ : ℝ) := by ring
    linarith
  have h3_2 : ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)) < ε'' := by
    dsimp [ε', ε'', η]
    have h1 : Δ / (N₀ : ℝ) ≤ η₂ / (2 * (N₀ : ℝ)) := by
      have := div_le_div_of_nonneg_right hΔ_le_eta hN₀_pos.le
      have heq : (η₂ / 2) / (N₀ : ℝ) = η₂ / (2 * (N₀ : ℝ)) := by ring
      linarith
    have h2 : 2 * (θ / 100) ≤ Δ / (500 * (N₀ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have heq : 2 * (θ / 100) * (500 * (N₀ : ℝ)) = θ * (10 * (N₀ : ℝ)) := by ring
      rw [heq]; linarith [hθ5, hθ_le_Δ]
    have h3 : Δ / (500 * (N₀ : ℝ)) < Δ / (2 * (N₀ : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < Δ * (N₀ : ℝ) := mul_pos hΔ_pos hN₀_pos
      linarith
    have h4 : Δ / (4 * (N₀ : ℝ)) + Δ / (4 * (N₀ : ℝ)) = Δ / (2 * (N₀ : ℝ)) := by ring
    have h5 : Δ / (2 * (N₀ : ℝ)) + Δ / (2 * (N₀ : ℝ)) = Δ / (N₀ : ℝ) := by ring
    linarith
  have h3_3 : 10 * η + 3 * μ < η₁ * (1 - 1 / (N₀ : ℝ)) := by
    dsimp [μ]
    have hterm : 6 * γ ≤ 6 * (1 / (L : ℝ)) / 5 := by
      dsimp [γ]
      have h1 : 6 * (1 / ((L : ℝ) * N₀)) = 6 / ((L : ℝ) * N₀) := by ring
      rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [show 6 * (1 / (L : ℝ)) * ((L : ℝ) * N₀) = 6 * (N₀ : ℝ) by field_simp [hL_pos.ne']]; linarith
    have hη₁_lb : 500 * θ ≤ η₁ := by linarith [hθ5, hθ_le_η₁]
    have hrhs : 400 * θ ≤ η₁ * (1 - 1 / (N₀ : ℝ)) := by
      have := mul_le_mul hη₁_lb hN45 (by norm_num) hη₁.le; linarith
    dsimp [η, σ]; linarith
  have h3_4 : (N₀ : ℝ) * (10 * η + 3 * μ) < min η₁ η₂ := by
    dsimp [μ]
    have hmul : (N₀ : ℝ) * (10 * η + 3 * (σ + 2 * γ)) =
        (N₀ : ℝ) * (10 * η + 3 * σ) + 6 * (1 / (L : ℝ)) := by
      dsimp [γ]
      have hterm : (N₀ : ℝ) * (6 * (1 / ((L : ℝ) * N₀))) = 6 * (1 / (L : ℝ)) := by
        field_simp [hN₀_pos.ne']
      calc (N₀ : ℝ) * (10 * η + 3 * (σ + 2 * (1 / ((L : ℝ) * N₀))))
          = (N₀ : ℝ) * (10 * η + 3 * σ) + (N₀ : ℝ) * (6 * (1 / ((L : ℝ) * N₀))) := by ring
        _ = (N₀ : ℝ) * (10 * η + 3 * σ) + 6 * (1 / (L : ℝ)) := by rw [hterm]
    rw [hmul]
    have h1 : (N₀ : ℝ) * (10 * η + 3 * σ) = 4 * θ * (N₀ : ℝ) / 10 := by dsimp [η, σ]; ring
    have hmin_lb : θ * (100 * (N₀ : ℝ)) ≤ min η₁ η₂ := le_min hθ_le_η₁ hθ_le_η₂
    have h6 : 6 * (1 / (L : ℝ)) < 6 * (θ / 10) := by linarith
    linarith [hθ5, hmin_lb, h1, h6]
  have h3_5 : (N₀ : ℝ) * (2 * η + μ) < η₂ / 4 := by
    dsimp [μ]
    have hmul : (N₀ : ℝ) * (2 * η + (σ + 2 * γ)) =
        (N₀ : ℝ) * (2 * η + σ) + 2 * (1 / (L : ℝ)) := by
      dsimp [γ]
      have hterm : (N₀ : ℝ) * (2 * (1 / ((L : ℝ) * N₀))) = 2 * (1 / (L : ℝ)) := by
        field_simp [hN₀_pos.ne']
      calc (N₀ : ℝ) * (2 * η + (σ + 2 * (1 / ((L : ℝ) * N₀))))
          = (N₀ : ℝ) * (2 * η + σ) + (N₀ : ℝ) * (2 * (1 / ((L : ℝ) * N₀))) := by ring
        _ = (N₀ : ℝ) * (2 * η + σ) + 2 * (1 / (L : ℝ)) := by rw [hterm]
    rw [hmul]
    have h1 : (N₀ : ℝ) * (2 * η + σ) = 12 * θ * (N₀ : ℝ) / 100 := by dsimp [η, σ]; ring
    have h2 : 2 * (1 / (L : ℝ)) < 2 * (θ / 10) := by linarith
    linarith [hθ5, hθ_le_η₂, h1, h2]
  exact ⟨hε'_pos, hε'_gt, hε''_pos, hε''_lt, hM₂_ge2, hσ_min_pos, hL_ge2,
    hσ_pos, hη_pos, hμ_pos, hN45, h2_1, h2_2, h3_1, h3_2, h3_3, h3_4, h3_5⟩

theorem main : H1 → H2 → H3 →
    OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 ε hεpos hεle1 habove hstrict N₀ hN₀_ge5 _hN₀_lt
  classical
  rcases hstrict with ⟨ε₂, hε₂pos, hε₂lt, m₂, hm₂, σ₂, hσ₂, η₂, hη₂, δ₂, hδ₂, C₂, hC₂, hstr⟩
  let Δ : ℝ := min (ε - ε₂) (η₂ / 2)
  let ε' : ℝ := ε + Δ / (4 * (N₀ : ℝ))
  let ε'' : ℝ := ε - Δ / (4 * (N₀ : ℝ))
  have hε'_gt_pre : ε < ε' := by
    dsimp [ε', Δ]
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
    have hΔ_pos : 0 < min (ε - ε₂) (η₂ / 2) := lt_min (by linarith) (by linarith)
    have : 0 < min (ε - ε₂) (η₂ / 2) / (4 * (N₀ : ℝ)) := by positivity
    linarith
  obtain ⟨m₁, hm₁, σ₁, hσ₁, η₁, hη₁, δ₁, hδ₁, C₁, hC₁, hab⟩ := habove ε' hε'_gt_pre
  let M₂ : ℕ := m₁ * m₂
  let σ_min : ℝ := min σ₁ σ₂
  let θ : ℝ := min (min η₁ η₂) (min σ_min Δ) / (100 * (N₀ : ℝ))
  let L : ℕ := max 2 (Nat.ceil (10 / θ) + 1)
  let σ : ℝ := θ / 10
  let η : ℝ := θ / 100
  let γ : ℝ := 1 / ((L : ℝ) * N₀)
  let μ : ℝ := σ + 2 * γ
  obtain ⟨hε'_pos, hε'_gt, hε''_pos, hε''_lt, hM₂_ge2, hσ_min_pos, hL_ge2,
    hσ_pos, hη_pos, hμ_pos, hN45, h2_1, h2_2, h3_1, h3_2, h3_3, h3_4, h3_5⟩ :=
    param_ineqs hεpos hε₂pos hε₂lt hm₁ hm₂ hN₀_ge5 hσ₁ hσ₂ hη₁ hη₂
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  let δ_min : ℝ := min δ₁ δ₂
  let C_min : ℝ := min C₁ C₂
  have hδ_min_p : 0 < δ_min := lt_min hδ₁ hδ₂
  have hC_min_p : 0 < C_min := lt_min hC₁ hC₂
  obtain ⟨δ₀₂, hδ₀₂, hH2⟩ := h2 m₁ M₂ N₀ L hm₁ hM₂_ge2 hN₀_ge5 hL_ge2 σ σ₁ σ_min η hσ_pos hσ₁ hσ_min_pos hη_pos h2_1 h2_2
  obtain ⟨δ₀₃, hδ₀₃, hH3⟩ := h3 ε₂ ε' ε'' η η₁ η₂ μ C_min N₀ hε₂pos hε'_pos hε''_pos hη_pos hη₁ hη₂ hμ_pos hC_min_p
    hN₀_ge5 h3_1 h3_2 h3_4 h3_5
  obtain ⟨δ_ρ, hδ_ρp, hδ_ρ⟩ := exists_rpow_le_one (K := 1 / min δ_min (1 / 4)) (α := 1 / (N₀ : ℝ))
    (by positivity) (by positivity)
  obtain ⟨δ_d1, hδ_d1p, hδ_d1⟩ := exists_rpow_le_one (K := 1 / (4 * min δ_min (1 / 2)))
    (α := 1 - 1 / (N₀ : ℝ)) (by positivity) (by linarith)
  change 0 < η at hη_pos
  change 0 < μ at hμ_pos
  change 10 * η + 3 * μ < η₁ * (1 - 1 / (N₀ : ℝ)) at h3_3
  let Kcwa : ℝ := 4608 * 16 * 512 * 49e12
  obtain ⟨δ_cwa, hδ_cwap, hδ_cwa⟩ := exists_rpow_le_one (K := Kcwa)
    (α := η₁ * (1 - 1 / (N₀ : ℝ)) - (7 * η + 3 * μ))
    (by dsimp [Kcwa]; positivity) (by linarith [h3_3, hη_pos])
  obtain ⟨δ_card, hδ_cardp, hδ_card⟩ := exists_rpow_le_one (K := 1)
    (α := η₁ * (1 - 1 / (N₀ : ℝ)) - 2 * η) one_pos (by linarith [h3_3, hη_pos, hμ_pos])
  obtain ⟨δ_sh, hδ_shp, hδ_sh⟩ := exists_rpow_le_one (K := 8)
    (α := η₁ * (1 - 1 / (N₀ : ℝ)) - (3 * η + 2 * μ))
    (by norm_num) (by linarith [h3_3, hη_pos, hμ_pos])
  let δL := min (min δ_ρ δ_d1) (min δ_cwa (min δ_card δ_sh))
  have hδLp : 0 < δL := lt_min (lt_min hδ_ρp hδ_d1p) (lt_min hδ_cwap (lt_min hδ_cardp hδ_shp))
  let m : ℕ := L * N₀ * m₁ * M₂
  have hm_ge2 : 2 ≤ m := by
    dsimp [m]
    have h1 : 1 ≤ N₀ * m₁ * M₂ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    calc 2 ≤ L := hL_ge2
      _ = L * 1 := (Nat.mul_one L).symm
      _ ≤ L * (N₀ * m₁ * M₂) := Nat.mul_le_mul_left L h1
      _ = L * N₀ * m₁ * M₂ := by ring
  refine ⟨ε'', hε''_pos, hε''_lt, m, hm_ge2, σ, hσ_pos, η, hη_pos,
    min (min δ₀₂ δ₀₃) δL, lt_min (lt_min hδ₀₂ hδ₀₃) hδLp, 1, one_pos, ?_⟩
  intro δ hδpos hδle T V hnc hfs hpl
  have hδ₂' : δ ≤ δ₀₂ := (hδle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ₃' : δ ≤ δ₀₃ := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδL' : δ ≤ δL := hδle.trans (min_le_right _ _)
  obtain ⟨n, Q₂, Tof, hn, hQ₂sub, hQ₂sep, hQ₂card, hTof_sub, hTof_disj, hTof_in,
    hTof_heavy, hTof_subscales, hQ₂fsM, hmass⟩ :=
    hH2 δ hδpos hδ₂' T V hnc hfs hpl
  let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
  let δ' : ℝ := δ / (4 * ρ)
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hδpos _
  have hδ'pos : 0 < δ' := by dsimp [δ']; positivity
  have hδ'eq : δ' = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) := by
    dsimp [δ', ρ]; rw [Real.rpow_sub hδpos, Real.rpow_one]; ring
  have hρ_min : ρ ≤ min δ_min (1 / 4) := by
    have h := hδ_ρ δ hδpos ((hδL'.trans (min_le_left _ _)).trans (min_le_left _ _))
    have hpos : 0 < min δ_min (1 / 4) := lt_min hδ_min_p (by norm_num)
    calc ρ = min δ_min (1 / 4) * (1 / min δ_min (1 / 4) * ρ) := by field_simp [hpos.ne']
      _ ≤ min δ_min (1 / 4) * 1 := mul_le_mul_of_nonneg_left h hpos.le
      _ = min δ_min (1 / 4) := mul_one _
  have hρle : ρ ≤ 1 / 4 := hρ_min.trans (min_le_right _ _)
  have hρle1 : ρ ≤ 1 := hρle.trans (by norm_num)
  have hρle_δ₁ : ρ ≤ δ₁ := (hρ_min.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρle_δ₂ : ρ ≤ δ₂ := (hρ_min.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ'_min : δ' ≤ min δ_min (1 / 2) := by
    have h := hδ_d1 δ hδpos ((hδL'.trans (min_le_left _ _)).trans (min_le_right _ _))
    have hpos : 0 < min δ_min (1 / 2) := lt_min hδ_min_p (by norm_num)
    rw [hδ'eq]
    calc (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ))
        = min δ_min (1 / 2) * (1 / (4 * min δ_min (1 / 2)) * δ ^ (1 - 1 / (N₀ : ℝ))) := by
            field_simp [hpos.ne']
      _ ≤ min δ_min (1 / 2) * 1 := mul_le_mul_of_nonneg_left h hpos.le
      _ = min δ_min (1 / 2) := mul_one _
  have hδ'_le1 : δ' ≤ δ₁ := (hδ'_min.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ'_half : δ' ≤ 1 / 2 := hδ'_min.trans (min_le_right _ _)
  have hδ'_neg : δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) ≤ δ' ^ (-η₁) := by
    rw [hδ'eq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδpos.le _), ← Real.rpow_mul hδpos.le]
    have h14 : (1 : ℝ) ≤ (1 / 4 : ℝ) ^ (-η₁) := by
      calc (1 : ℝ) = (1 / 4 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (1 / 4 : ℝ) ^ (-η₁) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    rw [show (1 - 1 / (N₀ : ℝ)) * -η₁ = -η₁ * (1 - 1 / (N₀ : ℝ)) by ring]
    calc δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) = 1 * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := (one_mul _).symm
      _ ≤ (1 / 4 : ℝ) ^ (-η₁) * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hδpos.le _)
  have hr0_eq : δ ^ (-σ) / (δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀))) ^ 2 = δ ^ (-μ) / ρ ^ 2 := by
    have h1 : δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀)) = ρ * δ ^ γ := by
      dsimp [ρ, γ]; rw [← Real.rpow_add hδpos]; congr 1
      field_simp [hL_pos.ne', hN₀_pos.ne']
    rw [h1, mul_pow]
    have h2 : (δ ^ γ) ^ 2 = δ ^ (2 * γ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; congr 1; push_cast; ring
    rw [h2, div_mul_eq_div_div, div_right_comm, ← Real.rpow_sub hδpos]
    congr 2; dsimp [μ]; ring
  rw [hr0_eq] at hQ₂card hTof_heavy
  -- Derive FS m₁ σ₁ ρ Q' and FS m₂ σ₂ ρ Q' for any Q' ⊆ Q₂ from hQ₂fsM
  have hQ₂_fs1 : ∀ Q' ⊆ Q₂, ∀ k ∈ Finset.Ioo 0 m₁, ∃ R : Finset (Direction 3 × Space 3),
      (R.card : ℝ) ≤ ρ ^ (-σ₁) / (ρ ^ ((k : ℝ) / m₁)) ^ 2 ∧
      ∀ p ∈ Q', ∃ q ∈ R, {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ ρ} ⊆
        {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • ↑q.1) ≤ ρ ^ ((k : ℝ) / m₁)} := by
    intro Q' hsub k hk
    rw [Finset.mem_Ioo] at hk
    have hk' : k * m₂ ∈ Finset.Ioo 0 M₂ := by
      rw [Finset.mem_Ioo]; dsimp [M₂]; exact ⟨Nat.mul_pos hk.1 (by omega), Nat.mul_lt_mul_of_pos_right hk.2 (by omega)⟩
    obtain ⟨R, hRc, hRcov⟩ := hQ₂fsM (k * m₂) hk'
    have hdiv : ((k * m₂ : ℕ) : ℝ) / (M₂ : ℝ) = (k : ℝ) / (m₁ : ℝ) := by
      dsimp [M₂]; push_cast; have hm2ne : (m₂ : ℝ) ≠ 0 := by positivity
      exact mul_div_mul_right (k : ℝ) (m₁ : ℝ) hm2ne
    rw [hdiv] at hRc hRcov
    have hpow : ρ ^ (-σ_min) ≤ ρ ^ (-σ₁) :=
      Real.rpow_le_rpow_of_exponent_ge hρpos hρle1 (by linarith [min_le_left σ₁ σ₂])
    exact ⟨R, hRc.trans (div_le_div_of_nonneg_right hpow (sq_nonneg _)), fun p hp => hRcov p (hsub hp)⟩
  have hQ₂_fs2 : ∀ Q' ⊆ Q₂, ∀ k ∈ Finset.Ioo 0 m₂, ∃ R : Finset (Direction 3 × Space 3),
      (R.card : ℝ) ≤ ρ ^ (-σ₂) / (ρ ^ ((k : ℝ) / m₂)) ^ 2 ∧
      ∀ p ∈ Q', ∃ q ∈ R, {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ ρ} ⊆
        {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • ↑q.1) ≤ ρ ^ ((k : ℝ) / m₂)} := by
    intro Q' hsub k hk
    rw [Finset.mem_Ioo] at hk
    have hk' : m₁ * k ∈ Finset.Ioo 0 M₂ := by
      rw [Finset.mem_Ioo]; dsimp [M₂]; exact ⟨Nat.mul_pos (by omega) hk.1, Nat.mul_lt_mul_of_pos_left hk.2 (by omega)⟩
    obtain ⟨R, hRc, hRcov⟩ := hQ₂fsM (m₁ * k) hk'
    have hdiv : ((m₁ * k : ℕ) : ℝ) / (M₂ : ℝ) = (k : ℝ) / (m₂ : ℝ) := by
      dsimp [M₂]; push_cast; have hm1ne : (m₁ : ℝ) ≠ 0 := by positivity
      exact mul_div_mul_left (k : ℝ) (m₂ : ℝ) hm1ne
    rw [hdiv] at hRc hRcov
    have hpow : ρ ^ (-σ_min) ≤ ρ ^ (-σ₂) :=
      Real.rpow_le_rpow_of_exponent_ge hρpos hρle1 (by linarith [min_le_right σ₁ σ₂])
    exact ⟨R, hRc.trans (div_le_div_of_nonneg_right hpow (sq_nonneg _)), fun p hp => hRcov p (hsub hp)⟩
  have hloc : ∀ q ∈ Q₂, ∀ Sq, MeasurableSet Sq →
      ENNReal.ofReal (δ ^ (3 * η + 2 * μ) * ((Tof q).card : ℝ) * δ ^ 2) ≤
        ∑ p ∈ Tof q, volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ δ} ∩ Sq) →
      ENNReal.ofReal (C_min * 64 * ρ ^ 2 * δ' ^ ε') ≤ volume Sq := by
    intro q hq Sq hSq_meas hSq_mass
    let M : ℝ := (T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2))
    let θ_sh : ℝ := δ ^ (3 * η + 2 * μ)
    have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hnc.2.1.card_pos
    have hMpos : 0 < M := by dsimp [M]; positivity
    have hθsh_pos : 0 < θ_sh := Real.rpow_pos_of_pos hδpos _
    have hab_d' : ∀ (T' : Finset (Direction 3 × Space 3)) (V' : Set (Space 3)),
        (MeasurableSet V' ∧ T'.Nonempty ∧ (∀ p ∈ T', ‖p.2‖ ≤ 2) ∧
          (∀ p ∈ T', ∀ q ∈ T', p ≠ q → δ' ≤ dist (p.1 : Space 3) ↑q.1 ∨ δ' ≤ dist p.2 q.2) ∧
          (T'.card : ℝ) ≤ δ' ^ (-η₁) / δ' ^ 2 ∧
          (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T'' ⊆ T',
            (∀ p ∈ T'', {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ δ'} ⊆
              (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
            (T''.card : ℝ) ≤ δ' ^ (-η₁) * (a * b * c) * T'.card) ∧
          (∀ p ∈ T', ENNReal.ofReal (δ' ^ η₁ * δ' ^ 2) ≤
            volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ δ'} ∩ V'))) →
        (∀ k ∈ Finset.Ioo 0 m₁, ∃ R : Finset (Direction 3 × Space 3),
          (R.card : ℝ) ≤ δ' ^ (-σ₁) / (δ' ^ ((k : ℝ) / m₁)) ^ 2 ∧
          ∀ p ∈ T', ∃ q ∈ R, {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • ↑p.1) ≤ δ'} ⊆
            {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • ↑q.1) ≤ δ' ^ ((k : ℝ) / m₁)}) →
        ENNReal.ofReal (C_min * δ' ^ ε') ≤ volume V' := by
      intro T' V' hnc' hfs'
      have hv := hab δ' hδ'pos hδ'_le1 T' V' hnc'
        ⟨T', Finset.Subset.refl _, by linarith [Nat.cast_nonneg (α := ℝ) T'.card], hfs'⟩
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂)
        (Real.rpow_nonneg hδ'pos.le _))).trans hv
    apply h1 hδpos hρpos hρle hδ'_half hη_pos hη₁ hσ₁ hC_min_p hMpos hθsh_pos
      hab_d' T V q (Tof q) Sq hnc hSq_meas (hTof_sub q hq) (hTof_in q hq)
      (hTof_heavy q hq) hSq_mass (hTof_subscales q hq)
    · have hc := hδ_cwa δ hδpos ((hδL'.trans (min_le_right _ _)).trans (min_le_left _ _))
      have hsimp : 4608 * δ ^ (-2 * η) * (16 / θ_sh) *
          (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) / M) =
          Kcwa * δ ^ (-(7 * η + 3 * μ)) :=
        cwa_alg_simp hδpos hρpos hTpos
      rw [hsimp]
      have hsplit : Kcwa * δ ^ (-(7 * η + 3 * μ)) =
          (Kcwa * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - (7 * η + 3 * μ))) *
            δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := by
        rw [mul_assoc Kcwa, ← Real.rpow_add hδpos]; congr 2; ring
      rw [hsplit]
      calc (Kcwa * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - (7 * η + 3 * μ))) *
            δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ)))
          ≤ 1 * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hδpos.le _)
        _ = δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := one_mul _
        _ ≤ δ' ^ (-η₁) := hδ'_neg
    · have hcd := hδ_card δ hδpos (((hδL'.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
      have hsplit : δ ^ (-2 * η) =
          (1 * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - 2 * η)) * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := by
        rw [one_mul, ← Real.rpow_add hδpos]; congr 1; ring
      rw [hsplit]
      calc (1 * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - 2 * η)) * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ)))
          ≤ 1 * δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := mul_le_mul_of_nonneg_right hcd (Real.rpow_nonneg hδpos.le _)
        _ = δ ^ (-η₁ * (1 - 1 / (N₀ : ℝ))) := one_mul _
        _ ≤ δ' ^ (-η₁) := hδ'_neg
    · have hsh := hδ_sh δ hδpos (((hδL'.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
      have hrhs : θ_sh / 2 * δ ^ 2 / (64 * ρ ^ 2) = (θ_sh / 8) * δ' ^ 2 := by
        dsimp [δ']; field_simp [hρpos.ne']; ring
      rw [hrhs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ')
      have hδ'_pos_le : δ' ^ η₁ ≤ δ ^ (η₁ * (1 - 1 / (N₀ : ℝ))) := by
        rw [hδ'eq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδpos.le _), ← Real.rpow_mul hδpos.le]
        have h14 : (1 / 4 : ℝ) ^ η₁ ≤ 1 := by
          calc (1 / 4 : ℝ) ^ η₁ ≤ (1 / 4 : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hη₁.le
            _ = 1 := Real.rpow_zero _
        rw [show (1 - 1 / (N₀ : ℝ)) * η₁ = η₁ * (1 - 1 / (N₀ : ℝ)) by ring]
        calc (1 / 4 : ℝ) ^ η₁ * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)))
            ≤ 1 * δ ^ (η₁ * (1 - 1 / (N₀ : ℝ))) := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hδpos.le _)
          _ = δ ^ (η₁ * (1 - 1 / (N₀ : ℝ))) := one_mul _
      refine hδ'_pos_le.trans ?_
      have hsplit : δ ^ (η₁ * (1 - 1 / (N₀ : ℝ))) =
          (δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - (3 * η + 2 * μ))) * θ_sh := by
        dsimp [θ_sh]; rw [← Real.rpow_add hδpos]; congr 1; ring
      rw [hsplit]
      have hdiv8 : δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - (3 * η + 2 * μ)) ≤ 1 / 8 := by linarith
      calc δ ^ (η₁ * (1 - 1 / (N₀ : ℝ)) - (3 * η + 2 * μ)) * θ_sh
          ≤ (1 / 8) * θ_sh := mul_le_mul_of_nonneg_right hdiv8 hθsh_pos.le
        _ = θ_sh / 8 := by ring
  have hvol := hH3 δ hδpos hδ₃' T V n Q₂ Tof hnc hn hQ₂sub hQ₂sep hQ₂card hTof_sub hTof_disj
    hTof_in hTof_heavy hloc
    (fun Q' hsub W hnc' => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂)
      (Real.rpow_nonneg hρpos.le _))).trans (hab ρ hρpos hρle_δ₁ Q' W hnc'
        ⟨Q', Finset.Subset.refl _, by linarith [Nat.cast_nonneg (α := ℝ) Q'.card], hQ₂_fs1 Q' hsub⟩))
    (fun Q' hsub W hnc' hsp' => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right C₁ C₂)
      (Real.rpow_nonneg hρpos.le _))).trans (hstr ρ hρpos hρle_δ₂ Q' W hnc' (hQ₂_fs2 Q' hsub) hsp'))
    hmass
  simpa only [one_mul] using hvol

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
