import OMAReductions.R_mo_507347_R1_H2_R2

/-!
Split H3 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_mo_507347_R1_H2_R2_H3_R1

open Real Filter Topology MeasureTheory ProbabilityTheory Set

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ a:ℝ, 0<a → OMA.S_mo_507347.H (2*k) a=0 →
    (∃ u v:ℝ, a<u ∧ u<v ∧ ∀ x:ℝ, a<x → (OMA.S_mo_507347.H (2*k) x=0 ↔ x=u ∨ x=v)) →
    ∀ G:ℝ→ℝ, AnalyticOnNhd ℝ G (Ici 0) →
      (∀ᶠ t:ℝ in 𝓝[>] 0, G t=1+2*(k:ℝ)* ∑' n:ℕ, (-1:ℝ)^n/((n:ℝ)+1)*
        (∫ x:ℝ in {x:ℝ | a < |x|},(OMA.S_mo_507347.H (2*k) x)^(n+2) ∂(gaussianReal 0 1))*
        t^(n+2)/((k*n+2*k).factorial:ℝ)) →
      ∀ t:ℝ, (1/5:ℝ)^k*Real.sqrt ((2*k).factorial:ℝ)≤t → 0≤G t

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∀ a:ℝ, 0<a → OMA.S_mo_507347.H (2*k) a=0 →
    (∃ u v:ℝ, a<u ∧ u<v ∧ ∀ x:ℝ, a<x → (OMA.S_mo_507347.H (2*k) x=0 ↔ x=u ∨ x=v)) →
    ∀ G:ℝ→ℝ, AnalyticOnNhd ℝ G (Ici 0) →
      (∀ᶠ t:ℝ in 𝓝[>] 0, G t=1+2*(k:ℝ)* ∑' n:ℕ, (-1:ℝ)^n/((n:ℝ)+1)*
        (∫ x:ℝ in {x:ℝ | a < |x|},(OMA.S_mo_507347.H (2*k) x)^(n+2) ∂(gaussianReal 0 1))*
        t^(n+2)/((k*n+2*k).factorial:ℝ)) →
      ∀ t:ℝ, (1/5:ℝ)^k*Real.sqrt ((2*k).factorial:ℝ)≤t → 0≤G t

theorem main : H1 → H2 → OMA.R_mo_507347_R1_H2_R2.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_mo_507347_R1_H2_R2_H3_R1
