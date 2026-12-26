import OMAStatements.S_aist_ovals_problem_benguria_loss

/-!
# Reduction of the Benguria-Loss Ovals Conjecture into 4 Self-Contained Steps

Source: https://arxiv.org/abs/2609.10775 (problem statement)
Proof architecture follows:
- Durvudkhan Suragan, *A Proof of the Ovals Conjecture*, arXiv:2611.31665 (2026)
- Jochen Denzler, *Existence and Regularity for a Curvature Dependent Variational Problem*,
  arXiv:1301.6322 (2013) / Trans. Amer. Math. Soc. 367 (2015), 3829-3845

We decompose the Benguria-Loss conjecture into four standalone lemmas (each < 512 KiB):
- `H1`: Suragan's ODE exclusion theorem (no forced closed orbit with zero cosine mean).
- `H2`: Existence, zero-set dichotomy, Euler-Lagrange regularity, and planarity of an H¹ minimizer
  whenever the Rayleigh inequality fails.
- `H3`: Case A (nowhere-vanishing minimizer): convex polar coordinates and rescaling produce a
  forced closed orbit violating `H1`.
- `H4`: Case B (D-shaped minimizer on `(0, L)`, `π < L ≤ 2π`): polar coordinates and Denzler's
  cubic-spline competitor yield a contradiction.
-/

open scoped BigOperators Real
open Filter Topology MeasureTheory Set intervalIntegral Function Real

namespace OMA.R_aist_ovals_problem_benguria_loss_R2

def H1 : Prop :=
  ∀ (c P : ℝ) (Y₁ Y₂ θ : ℝ → ℝ), c ≠ 0 → 0 < P →
    (∀ t, HasDerivAt Y₁ (deriv Y₁ t) t ∧ HasDerivAt Y₂ (deriv Y₂ t) t ∧
      HasDerivAt (deriv Y₁) (-Y₁ t - c * Y₂ t ^ 2 / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t ∧
      HasDerivAt (deriv Y₂) (-Y₂ t + c * (Y₁ t * Y₂ t) / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t) →
    Periodic Y₁ P → Periodic Y₂ P → (∀ t, 0 < Y₁ t ^ 2 + Y₂ t ^ 2) →
    (∀ t, HasDerivAt θ (deriv θ t) t) → (∀ t, 0 < deriv θ t) →
    (∀ t, θ (t + P) = θ t + 2 * π) →
    (∀ t, Y₁ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * cos (θ t) ∧
          Y₂ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * sin (θ t)) →
    ∫ t in (0 : ℝ)..P, Y₁ t / √(Y₁ t ^ 2 + Y₂ t ^ 2) ≠ 0

def H2 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
  let V := EuclideanSpace ℝ (Fin m)
  let p2 := 2 * π
  let mu := volume.restrict (Ioc (0 : ℝ) p2)
  let ev (q : V) (h : ℝ → V) (s : ℝ) := q + ∫ t in (0 : ℝ)..s, h t
  let en (h : ℝ → V) := ∫ s in (0 : ℝ)..p2, ‖h s‖ ^ 2
  let sg (v : V) := ‖v‖⁻¹ • v
  let adm (q : V) (h : ℝ → V) :=
    Periodic h p2 ∧ MemLp h 2 mu ∧ ∫ t in (0 : ℝ)..p2, h t = 0 ∧
    ∫ s in (0 : ℝ)..p2, ‖ev q h s‖ ^ 2 = 1 ∧
    ∃ u : ℝ → V, AEStronglyMeasurable u mu ∧ (∀ᵐ s ∂mu, ‖u s‖ ≤ 1) ∧
      (∀ᵐ s ∂mu, ev q h s ≠ 0 → u s = sg (ev q h s)) ∧ ∫ s in (0 : ℝ)..p2, u s = 0
  let fc (ν v : V) := ‖v‖⁻¹ • (ν - inner ℝ (sg v) ν • sg v)
  ∀ γ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ → Periodic γ p2 → (∀ s, ‖deriv γ s‖ = 1) →
  ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → Periodic φ p2 →
  ∫ s in (0 : ℝ)..p2, deriv φ s ^ 2 + ‖deriv (deriv γ) s‖ ^ 2 * φ s ^ 2 < ∫ s in (0 : ℝ)..p2, φ s ^ 2 →
  ∃ (q : V) (h ψ' : ℝ → V) (e₁ e₂ : V) (ν L : ℝ),
    adm q h ∧ 0 < en h ∧ en h < 1 ∧ (∀ q' h', adm q' h' → en h ≤ en h') ∧
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧ 0 < ν ∧ π < L ∧ L ≤ p2 ∧
    (∀ s ∈ Ioo 0 L, ev q h s ≠ 0 ∧ HasDerivAt (ev q h) (ψ' s) s ∧
      HasDerivAt ψ' (-(en h • ev q h s) - fc (ν • e₁) (ev q h s)) s ∧
      ev q h s = inner ℝ e₁ (ev q h s) • e₁ + inner ℝ e₂ (ev q h s) • e₂ ∧
      ψ' s = inner ℝ e₁ (ψ' s) • e₁ + inner ℝ e₂ (ψ' s) • e₂) ∧
    ((L = p2 ∧ (∀ s, ev q h s ≠ 0) ∧ Periodic ψ' p2 ∧
        (∀ s, HasDerivAt (ev q h) (ψ' s) s ∧ HasDerivAt ψ' (-(en h • ev q h s) - fc (ν • e₁) (ev q h s)) s) ∧
        ∫ s in (0 : ℝ)..p2, sg (ev q h s) = 0) ∨
     (ev q h 0 = 0 ∧ (∀ s ∈ Icc L p2, ev q h s = 0) ∧
        ∫ s in (0 : ℝ)..L, sg (ev q h s) = (-(p2 - L)) • e₁))

def H3 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
  let V := EuclideanSpace ℝ (Fin m)
  let p2 := 2 * π
  let mu := volume.restrict (Ioc (0 : ℝ) p2)
  let ev (q : V) (h : ℝ → V) (s : ℝ) := q + ∫ t in (0 : ℝ)..s, h t
  let en (h : ℝ → V) := ∫ s in (0 : ℝ)..p2, ‖h s‖ ^ 2
  let sg (v : V) := ‖v‖⁻¹ • v
  let adm (q : V) (h : ℝ → V) :=
    Periodic h p2 ∧ MemLp h 2 mu ∧ ∫ t in (0 : ℝ)..p2, h t = 0 ∧
    ∫ s in (0 : ℝ)..p2, ‖ev q h s‖ ^ 2 = 1 ∧
    ∃ u : ℝ → V, AEStronglyMeasurable u mu ∧ (∀ᵐ s ∂mu, ‖u s‖ ≤ 1) ∧
      (∀ᵐ s ∂mu, ev q h s ≠ 0 → u s = sg (ev q h s)) ∧ ∫ s in (0 : ℝ)..p2, u s = 0
  let fc (ν v : V) := ‖v‖⁻¹ • (ν - inner ℝ (sg v) ν • sg v)
  ∀ (q : V) (h ψ' : ℝ → V) (e₁ e₂ : V) (ν : ℝ),
    adm q h → 0 < en h → en h < 1 → (∀ q' h', adm q' h' → en h ≤ en h') →
    ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → 0 < ν →
    (∀ s ∈ Ioo 0 p2,
      ev q h s = inner ℝ e₁ (ev q h s) • e₁ + inner ℝ e₂ (ev q h s) • e₂ ∧
      ψ' s = inner ℝ e₁ (ψ' s) • e₁ + inner ℝ e₂ (ψ' s) • e₂) →
    (∀ s, ev q h s ≠ 0) → Periodic ψ' p2 →
    (∀ s, HasDerivAt (ev q h) (ψ' s) s ∧ HasDerivAt ψ' (-(en h • ev q h s) - fc (ν • e₁) (ev q h s)) s) →
    ∫ s in (0 : ℝ)..p2, sg (ev q h s) = 0 →
    ∃ (c P : ℝ) (Y₁ Y₂ θ : ℝ → ℝ), c ≠ 0 ∧ 0 < P ∧
      (∀ t, HasDerivAt Y₁ (deriv Y₁ t) t ∧ HasDerivAt Y₂ (deriv Y₂ t) t ∧
        HasDerivAt (deriv Y₁) (-Y₁ t - c * Y₂ t ^ 2 / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t ∧
        HasDerivAt (deriv Y₂) (-Y₂ t + c * (Y₁ t * Y₂ t) / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t) ∧
      Periodic Y₁ P ∧ Periodic Y₂ P ∧ (∀ t, 0 < Y₁ t ^ 2 + Y₂ t ^ 2) ∧
      (∀ t, HasDerivAt θ (deriv θ t) t) ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + P) = θ t + 2 * π) ∧
      (∀ t, Y₁ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * cos (θ t) ∧
            Y₂ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * sin (θ t)) ∧
      ∫ t in (0 : ℝ)..P, Y₁ t / √(Y₁ t ^ 2 + Y₂ t ^ 2) = 0

def H4 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
  let V := EuclideanSpace ℝ (Fin m)
  let p2 := 2 * π
  let mu := volume.restrict (Ioc (0 : ℝ) p2)
  let ev (q : V) (h : ℝ → V) (s : ℝ) := q + ∫ t in (0 : ℝ)..s, h t
  let en (h : ℝ → V) := ∫ s in (0 : ℝ)..p2, ‖h s‖ ^ 2
  let sg (v : V) := ‖v‖⁻¹ • v
  let adm (q : V) (h : ℝ → V) :=
    Periodic h p2 ∧ MemLp h 2 mu ∧ ∫ t in (0 : ℝ)..p2, h t = 0 ∧
    ∫ s in (0 : ℝ)..p2, ‖ev q h s‖ ^ 2 = 1 ∧
    ∃ u : ℝ → V, AEStronglyMeasurable u mu ∧ (∀ᵐ s ∂mu, ‖u s‖ ≤ 1) ∧
      (∀ᵐ s ∂mu, ev q h s ≠ 0 → u s = sg (ev q h s)) ∧ ∫ s in (0 : ℝ)..p2, u s = 0
  let fc (ν v : V) := ‖v‖⁻¹ • (ν - inner ℝ (sg v) ν • sg v)
  ∀ (q : V) (h ψ' : ℝ → V) (e₁ e₂ : V) (ν L : ℝ),
    adm q h → 0 < en h → en h < 1 → (∀ q' h', adm q' h' → en h ≤ en h') →
    ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → 0 < ν → π < L → L ≤ p2 →
    (∀ s ∈ Ioo 0 L, ev q h s ≠ 0 ∧ HasDerivAt (ev q h) (ψ' s) s ∧
      HasDerivAt ψ' (-(en h • ev q h s) - fc (ν • e₁) (ev q h s)) s ∧
      ev q h s = inner ℝ e₁ (ev q h s) • e₁ + inner ℝ e₂ (ev q h s) • e₂ ∧
      ψ' s = inner ℝ e₁ (ψ' s) • e₁ + inner ℝ e₂ (ψ' s) • e₂) →
    ev q h 0 = 0 → (∀ s ∈ Icc L p2, ev q h s = 0) →
    ∫ s in (0 : ℝ)..L, sg (ev q h s) = (-(p2 - L)) • e₁ →
    False

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_aist_ovals_problem_benguria_loss.main := by
  intro h1 h2 h3 h4 m hm γ hγ_s hγ_p hγ_u φ hφ_s hφ_p
  by_contra hfail
  push Not at hfail
  obtain ⟨q, h, ψ', e₁, e₂, ν, L, hadm, hpos, hlt, hmin, he₁, he₂, h12, hν, hL_gt, hL_le, hIoo, hcases⟩ :=
    h2 m hm γ hγ_s hγ_p hγ_u φ hφ_s hφ_p hfail
  rcases hcases with ⟨hLp, hnz, hper, hdall, hmean⟩ | ⟨h0, hzero, hmeanB⟩
  · subst hLp
    obtain ⟨c, P, Y₁, Y₂, θ, hc, hP, hosc, hp1, hp2, hsq, hθd, hθp, hθt, hpol, hiz⟩ :=
      h3 m hm q h ψ' e₁ e₂ ν hadm hpos hlt hmin he₁ he₂ h12 hν
        (fun s hs => ⟨(hIoo s hs).2.2.2.1, (hIoo s hs).2.2.2.2⟩) hnz hper hdall hmean
    exact h1 c P Y₁ Y₂ θ hc hP hosc hp1 hp2 hsq hθd hθp hθt hpol hiz
  · exact h4 m hm q h ψ' e₁ e₂ ν L hadm hpos hlt hmin he₁ he₂ h12 hν hL_gt hL_le hIoo h0 hzero hmeanB

end OMA.R_aist_ovals_problem_benguria_loss_R2
