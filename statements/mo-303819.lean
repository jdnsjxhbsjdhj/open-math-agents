import Mathlib

/-!
# Residues along S and the class of S in V (Hodge--Atiyah, q = 2)

Source: https://mathoverflow.net/questions/303819

For a complex manifold V and a divisor S with irreducible components S_k, Hodge and Atiyah identify the connecting map
H^0(R^1(S)) -> H^1(d Omega^0(*S)) of 0 -> d Omega^0(*S) -> Phi^1(*S) -> R^1(S) -> 0 with the map
H_(2n-2)(S) -> H_(2n-2)(V) of the inclusion. The question asks for the argument. It is a comparison of Cech cocycles, and it
is carried out here on an arbitrary complex manifold V.

Data: an open cover U_a of V on whose members S_k has a local equation f_(k,a) (holomorphic, vanishing exactly on S_k), and
holomorphic logarithms h_(k,a,b) of the transition functions: f_(k,a) = exp(2 pi i h_(k,a,b)) f_(k,b) on U_a cap U_b. Set
n_(k,a,b,c) = h_(k,a,b) + h_(k,b,c) - h_(k,a,c), the obstruction cocycle of the line bundle O(S_k).

A section of R^1(S) with residues c_k along S_k is lifted on U_a to omega_a = (2 pi i)^(-1) sum_k c_k df_(k,a) / f_(k,a).

1. omega_a - omega_b = d(sum_k c_k h_(k,a,b)) on U_a cap U_b off S, with h holomorphic also along S. So the image of (c_k) in
   H^1(d Omega^0(*S)) is the class of the cocycle d(sum_k c_k h_(k,a,b)).
2. n_k takes integer values, is continuous (locally constant) and a cocycle. So under H^1(d Omega^0(*S)) = H^2(V, C), the
   connecting map of 0 -> C -> Omega^0(*S) -> d Omega^0(*S) -> 0, the image is sum_k c_k [n_k], and [n_k] is an integral class.
3. [n_k] is topological: it can be computed from any merely continuous local equations f' = exp(2 pi i u) f of S_k with
   continuous logarithms h' of their transition functions; the two integral cocycles differ by the coboundary of an integral
   cochain. This is the description of the image of the fundamental class of S_k in H^2(V, Z) = H_(2n-2)(V, Z), as the first
   Chern class of O(S_k), or as the cocycle of the local winding numbers around S_k.
4. Exactness: if sum_k c_k n_k becomes trivial through a constant cochain e and functions w_a holomorphic off S, then the
   corrected forms omega_a - dw_a agree on overlaps, so the residues (c_k) come from a global closed form.

The identification of the class of [n_k] with the Poincare dual of S_k is classical and is quoted, not formalized.
-/

open Topology Manifold

namespace OMA.S_mo_303819

/-- The factor 2 pi i. -/
noncomputable def tau : ℂ := 2 * Real.pi * Complex.I

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Type} [TopologicalSpace V] [ChartedSpace E V]

/-- The differential of a complex function on V, as a 1-form. -/
noncomputable def d (f : V → ℂ) (x : V) : TangentSpace 𝓘(ℂ, E) x →L[ℂ] ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x

/-- Holomorphic on an open set of V. -/
def Hol (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Type} [TopologicalSpace V] [ChartedSpace E V]
    (f : V → ℂ) (U : Set V) : Prop := MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f U

/-- Local equations f a of a closed set S on the members U a of an open cover, with logarithms h a b of the transition
functions, all in the class of functions Reg (holomorphic or continuous). -/
structure Equations {V : Type} [TopologicalSpace V] (Reg : (V → ℂ) → Set V → Prop) {ι : Type} (U : ι → Set V) (S : Set V)
    (f : ι → V → ℂ) (h : ι → ι → V → ℂ) : Prop where
  reg : ∀ a, Reg (f a) (U a)
  zero : ∀ a, ∀ x ∈ U a, f a x = 0 ↔ x ∈ S
  reg_log : ∀ a b, Reg (h a b) (U a ∩ U b)
  trans : ∀ a b, ∀ x ∈ U a ∩ U b, f a x = Complex.exp (tau * h a b x) * f b x

/-- The coboundary of a 1-cochain. -/
def cobound {V ι A : Type} [AddCommGroup A] (h : ι → ι → V → A) (a b c : ι) (x : V) : A :=
  h a b x + h b c x - h a c x

/-- The local lift of the residue data c: the logarithmic form (2 pi i)^(-1) sum_k c_k df_k / f_k. -/
noncomputable def logForm {κ : Type} [Fintype κ] (c : κ → ℂ) (f : κ → V → ℂ) (x : V) :
    TangentSpace 𝓘(ℂ, E) x →L[ℂ] ℂ :=
  ∑ k, (c k * (tau * f k x)⁻¹) • d (E := E) (f k) x

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Type) [TopologicalSpace V] [ChartedSpace E V]
      [IsManifold 𝓘(ℂ, E) 1 V] (ι κ : Type) [Fintype κ] (U : ι → Set V) (S : κ → Set V)
      (f : κ → ι → V → ℂ) (h : κ → ι → ι → V → ℂ),
      (∀ a, IsOpen (U a)) → (⋃ a, U a) = Set.univ → (∀ k, Dense (S k)ᶜ) →
      (∀ k, Equations (Hol E) U (S k) (f k) (h k)) →
      -- 1. the connecting map
      (∀ (c : κ → ℂ) (a b : ι) (x : V), x ∈ U a ∩ U b → (∀ k, x ∉ S k) →
        logForm (E := E) c (fun k => f k a) x - logForm (E := E) c (fun k => f k b) x =
          d (E := E) (fun y => ∑ k, c k * h k a b y) x) ∧
      -- 2. the second connecting map gives integral cocycles
      (∃ n : κ → ι → ι → ι → V → ℤ,
        (∀ k a b c, ContinuousOn (n k a b c) (U a ∩ U b ∩ U c)) ∧
        (∀ k a b c, ∀ x ∈ U a ∩ U b ∩ U c, cobound (h k) a b c x = n k a b c x) ∧
        (∀ k a b c e, ∀ x ∈ U a ∩ U b ∩ U c ∩ U e,
          n k b c e x - n k a c e x + n k a b e x - n k a b c x = 0) ∧
        (∀ (c : κ → ℂ) (a b e : ι), ∀ x ∈ U a ∩ U b ∩ U e,
          cobound (fun a b y => ∑ k, c k * h k a b y) a b e x = ∑ k, c k * n k a b e x) ∧
        -- 3. the integral class is topological
        (∀ (k : κ) (f' : ι → V → ℂ) (h' : ι → ι → V → ℂ) (u : ι → V → ℂ),
          Equations ContinuousOn U (S k) f' h' → (∀ a, ContinuousOn (u a) (U a)) →
          (∀ a, ∀ x ∈ U a, f' a x = Complex.exp (tau * u a x) * f k a x) →
          ∃ m : ι → ι → V → ℤ, (∀ a b, ContinuousOn (m a b) (U a ∩ U b)) ∧
            ∀ a b c, ∀ x ∈ U a ∩ U b ∩ U c, cobound h' a b c x = n k a b c x + cobound m a b c x)) ∧
      -- 4. exactness
      (∀ (c : κ → ℂ) (e : ι → ι → V → ℂ) (w : ι → V → ℂ),
        (∀ a b, ∀ x ∈ U a ∩ U b, ∀ᶠ y in 𝓝 x, e a b y = e a b x) →
        (∀ a, Hol E (w a) (U a \ ⋃ k, S k)) → (∀ k, IsClosed (S k)) →
        (∀ a b, ∀ x ∈ U a ∩ U b, (∀ k, x ∉ S k) → ∑ k, c k * h k a b x - e a b x = w a x - w b x) →
        ∃ Ω : ∀ x : V, TangentSpace 𝓘(ℂ, E) x →L[ℂ] ℂ, ∀ a, ∀ x ∈ U a, (∀ k, x ∉ S k) →
          Ω x = logForm (E := E) c (fun k => f k a) x - d (E := E) (w a) x) := by
  sorry

end OMA.S_mo_303819
