import Mathlib

/- The Kaehler cone of CP^n # CP^n (with reversed orientation), that is, of the blow-up X of CP^n at a point.

   X is a smooth projective toric variety. Its fan in R^n has the n+2 rays e_1, ..., e_n (`inl i`),
   -(e_1+...+e_n) (`inr false`, the pullback H of a hyperplane) and e_1+...+e_n (`inr true`, the exceptional
   divisor E). The 2n maximal cones are indexed by (i, s): all e_j with j ≠ i together with the ray `inr s`.
   A class aH - bE is Kaehler on a smooth projective toric variety iff its support function is strictly convex:
   for every maximal cone there is m with <m,u> = -coefficient on the rays of the cone and > -coefficient on all
   other rays. The theorem checks that these cones cover R^n and that the criterion holds exactly when 0 < b < a.

   Scope: the toric ampleness criterion and the identification of the Kaehler cone with the real ample cone are
   the standard theorems (Cox-Little-Schenck, Theorem 6.1.14) and are not re-proved here. -/
namespace OMA.S_mo_282109


theorem main :
    ∀ n : ℕ, 2 ≤ n →
      let u : Fin n ⊕ Bool → Fin n → ℝ :=
        Sum.elim (fun i => Pi.single i 1) (fun s => fun _ => if s then 1 else -1)
      let inCone : Fin n × Bool → Fin n ⊕ Bool → Prop :=
        fun σ => Sum.elim (fun j => j ≠ σ.1) (fun s => s = σ.2)
      (∀ x : Fin n → ℝ, ∃ σ : Fin n × Bool, ∃ c : Fin n ⊕ Bool → ℝ,
          (∀ ρ, 0 ≤ c ρ) ∧ (∀ ρ, ¬ inCone σ ρ → c ρ = 0) ∧ x = ∑ ρ, c ρ • u ρ) ∧
      ∀ a b : ℝ,
        let D : Fin n ⊕ Bool → ℝ := Sum.elim (fun _ => 0) (fun s => if s then -b else a)
        (∀ σ : Fin n × Bool, ∃ m : Fin n → ℝ,
            (∀ ρ, inCone σ ρ → ∑ k, m k * u ρ k = -D ρ) ∧
            (∀ ρ, ¬ inCone σ ρ → -D ρ < ∑ k, m k * u ρ k)) ↔
          0 < b ∧ b < a := by
  sorry

end OMA.S_mo_282109
