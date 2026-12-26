import Mathlib

/-!
# Finite Descent Obstruction `X^f`: Global Inclusion, Functoriality, and Quotients

Source: https://mathoverflow.net/questions/435462 (question body defining the
finite descent obstruction set `X^f ⊆ ∏_v X(k_v)` as local tuples admitting a
global section `s : G_k → π₁(X)` with `s ∘ α_v = β_v ∘ σ_v(P_v)` for every
place `v`).

Abstracting the Galois groups `G, G_v v`, fundamental groups `P, P_v v`,
restriction maps `α_v : G_v v →* G`, `β_v : P_v v →* P`, and section maps
`σ : X → (G →* P)`, `σ_v : X_v v → (G_v v →* P_v v)`, define
`Xf := {pts : ∀ v, X_v v | ∃ s : G →* P, ∀ v, s.comp (α v) = (β v).comp (σ_v v (pts v))}`.
This statement formalizes:
1. **Global points lie in `X^f`:** if `loc : ∀ v, X → X_v v` satisfies the
   local-global square `(σ x).comp (α v) = (β v).comp (σ_v v (loc v x))` for
   all `x, v`, then `(fun v ↦ loc v x) ∈ Xf` for every `x : X`.
2. **Functoriality:** given a morphism inducing `f_v : X_v v → Y_v v` and
   `g : P →* Q`, `g_v : P_v v →* Q_v v` with `g ∘ β_v = β'_v ∘ g_v` and
   `g_v ∘ σ_v = τ_v ∘ f_v`, the map `pts ↦ (fun v ↦ f_v v (pts v))` sends `X^f`
   into `Y^f`.
3. **Descent along quotient groups:** for any group homomorphism `π : P →* Q`,
   the weaker obstruction `X^{f,Q}` requiring a section `t : G →* Q` with
   `t ∘ α_v = π ∘ β_v ∘ σ_v(P_v)` always contains `X^f` (and coincides with
   `X^f` when `π` is a group isomorphism).

What is not formalized: étale fundamental groups `π₁^{ét}(X)`, adelic topology
on `∏_v X(k_v)`, or equivalence with the étale-Brauer/torsor descent sets.

Credit: @yhay81
-/

namespace OMA.S_mo_435462

theorem main : ∀ (V G P : Type) [Group G] [Group P] (G_v P_v X_v : V → Type) [∀ v, Group (G_v v)] [∀ v, Group (P_v v)] (α : ∀ v, G_v v →* G) (β : ∀ v, P_v v →* P) (σ_v : ∀ v, X_v v → (G_v v →* P_v v)), let Xf : Set (∀ v, X_v v) := {pts | ∃ s : G →* P, ∀ v, s.comp (α v) = (β v).comp (σ_v v (pts v))}; (∀ (X : Type) (σ : X → (G →* P)) (loc : ∀ v, X → X_v v), (∀ x v, (σ x).comp (α v) = (β v).comp (σ_v v (loc v x))) → ∀ x : X, (fun v ↦ loc v x) ∈ Xf) ∧ (∀ (Q : Type) [Group Q] (Q_v Y_v : V → Type) [∀ v, Group (Q_v v)] (β' : ∀ v, Q_v v →* Q) (τ_v : ∀ v, Y_v v → (G_v v →* Q_v v)) (g : P →* Q) (g_v : ∀ v, P_v v →* Q_v v) (f_v : ∀ v, X_v v → Y_v v), (∀ v, g.comp (β v) = (β' v).comp (g_v v)) → (∀ v p, (g_v v).comp (σ_v v p) = τ_v v (f_v v p)) → ∀ pts ∈ Xf, ∃ t : G →* Q, ∀ v, t.comp (α v) = (β' v).comp (τ_v v (f_v v (pts v)))) ∧ (∀ (Q : Type) [Group Q] (π : P →* Q), let XfQ : Set (∀ v, X_v v) := {pts | ∃ t : G →* Q, ∀ v, t.comp (α v) = (π.comp (β v)).comp (σ_v v (pts v))}; Xf ⊆ XfQ ∧ (∀ e : P ≃* Q, π = e.toMonoidHom → Xf = XfQ)) := by sorry

end OMA.S_mo_435462
