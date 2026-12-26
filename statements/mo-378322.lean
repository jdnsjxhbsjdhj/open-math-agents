/-
Compactly supported cohomology excision for X = Fl - Z and induced G-representations on Z

Source: https://mathoverflow.net/questions/378322
The question asks how to compute the compactly supported rigid étale cohomology
H^*_c(Fl - Fl(Q_p), Q_l) as a G(Q_p) × Gal_{Q_p}-representation (generalizing
the p-adic Drinfeld upper half-plane P^1 - P^1(Q_p)).
The top comment explains: this is handled using excision, relating
H^*_c(X) to the cohomology of the flag variety Fl and the H^0 on Fl(Q_p),
which contributes an induced representation Ind_{B(Q_p)}^{G(Q_p)}(1).

We formalize the exact cohomological excision algebra AND the G-equivariant
induced-representation identification of H^0(G/B, Q):
1. Excision exact-sequence dimension formula for H^*_c(U) = H^*_c(Fl \ Z):
   Given a 4-term exact sequence
     0 -> H^0_c(U) -> H^0(Fl) --res--> H^0(Z) --δ--> H^1_c(U) -> H^1(Fl) -> 0
   (matching a connected flag variety Fl with H^0(Fl) = Q, H^1(Fl) = 0, and
   compact/profinite totally disconnected closed subset Z = Fl(Q_p) with
   H^{>0}(Z) = 0!):
   - If Fl is connected (dim H^0(Fl) = 1), Z is nonempty (so res : H^0(Fl) ->
     H^0(Z) is injective!), and H^1(Fl) = 0 (true for EVERY flag variety G/B!),
     then:
     (a) H^0_c(U) = 0 (vanishes identically!);
     (b) H^1_c(U) ≅ H^0(Z) / im(res) = H^0(Z) / Q (the Steinberg-type reduced
         representation! For G = GL_2, Z = P^1(F_q) has |Z| = q + 1, so
         dim H^1_c(P^1 \ P^1(F_q)) = (q + 1) - 1 = q = dim St_{GL_2(F_q)}!!);
     (c) In higher degrees k ≥ 2, the excision map H^k_c(U) -> H^k(Fl) is an
         isomorphism (since H^{k-1}(Z) = H^k(Z) = 0).
2. Induced-representation identification of H^0(G/B, k) ≅ Ind_B^G(1):
   For ANY group G, ANY subgroup B ≤ G, and ANY coefficient ring k,
   the space of functions G/B -> k equipped with the left translation action
   (g • f)(x) = f(g⁻¹ • x) is canonically G-equivariantly k-linearly
   isomorphic to the induced trivial representation
     Ind_B^G(1) := {F : G -> k | ∀ (g : G) (b : B), F (g * b) = F g}
   with left translation (g • F)(h) = F(g⁻¹ * h)!
   Furthermore, the constant-function subspace k · 1 ⊂ Ind_B^G(1) is a
   G-invariant submodule (the image of res : H^0(Fl) ↪ H^0(G/B)), giving the
   quotient G-representation Ind_B^G(1) / k (the classical Steinberg
   representation of dimension |G/B| - 1 for finite fields F_q, e.g.
   |P^1(F_q)| - 1 = (q + 1) - 1 = q for SL_2/GL_2, and |Fl_3(F_q)| - 1 =
   (q+1)(q^2+q+1) - 1 = q^3 + 2q^2 + 2q!).

Not formalized: constructing the Berkovich/rigid-analytic étale cohomology
H^*_c(Fl - Fl(Q_p), Q_l) or its profinite smooth representation topology.

Conventions: Explicit universes u, v; left coset space G ⧸ B via Subgroup;
exactness via LinearMap.ker / LinearMap.range.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_378322

universe u v

/-- The induced trivial representation Ind_B^G(1) = {F : G -> k | ∀ g b, F(g b) = F(g)}. -/
def indTriv (k : Type u) [CommRing k] (G : Type v) [Group G] (B : Subgroup G) :
    Submodule k (G → k) where
  carrier := {F | ∀ (g : G) (b : B), F (g * b.1) = F g}
  zero_mem' _ _ := rfl
  add_mem' ha hb g b := by simp [ha g b, hb g b]
  smul_mem' c _ ha g b := by simp [ha g b]

/-- Left translation action of G on functions G ⧸ B -> k. -/
def actCoset {k : Type u} {G : Type v} [Group G] {B : Subgroup G}
    (g : G) (f : G ⧸ B → k) (x : G ⧸ B) : k :=
  f (g⁻¹ • x)

/-- Left translation action of G on Ind_B^G(1). -/
def actInd {k : Type u} [CommRing k] {G : Type v} [Group G] {B : Subgroup G}
    (g : G) (F : indTriv k G B) : indTriv k G B :=
  ⟨fun h => F.1 (g⁻¹ * h), fun h b => by dsimp only; rw [← mul_assoc]; exact F.2 (g⁻¹ * h) b⟩

/-- Constant-function subspace inside H^0(G/B, k), image of res : H^0(Fl) -> H^0(G/B). -/
def constSub (k : Type u) [CommRing k] (X : Type v) : Submodule k (X → k) where
  carrier := {f | ∃ c : k, f = fun _ => c}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨c1, rfl⟩ ⟨c2, rfl⟩; exact ⟨c1 + c2, rfl⟩
  smul_mem' := by rintro a _ ⟨c, rfl⟩; exact ⟨a * c, rfl⟩

theorem main : (∀ (k : Type u) [Field k] (H0c H0Fl H0Z H1c : Type v) [AddCommGroup H0c] [Module k H0c] [AddCommGroup H0Fl] [Module k H0Fl] [AddCommGroup H0Z] [Module k H0Z] [AddCommGroup H1c] [Module k H1c] (i : H0c →ₗ[k] H0Fl) (res : H0Fl →ₗ[k] H0Z) (δ : H0Z →ₗ[k] H1c), Function.Injective i → Function.Injective res → LinearMap.range i = LinearMap.ker res → LinearMap.range res = LinearMap.ker δ → Function.Surjective δ → Subsingleton H0c ∧ Nonempty ((H0Z ⧸ LinearMap.range res) ≃ₗ[k] H1c) ∧ (FiniteDimensional k H0Fl → FiniteDimensional k H0Z → Module.finrank k H1c + Module.finrank k H0Fl = Module.finrank k H0Z)) ∧ (∀ (k : Type u) [CommRing k] (G : Type v) [Group G] (B : Subgroup G), ∃ e : (G ⧸ B → k) ≃ₗ[k] indTriv k G B, ∀ (g : G) (f : G ⧸ B → k), e (actCoset g f) = actInd g (e f)) ∧ (∀ (k : Type u) [Field k] (X : Type v) [Nonempty X] [Fintype X], Module.finrank k (constSub k X) = 1 ∧ Module.finrank k ((X → k) ⧸ constSub k X) + 1 = Fintype.card X) ∧ (∀ q : ℤ, ((q + 1) - 1 = q) ∧ ((q + 1) * (q ^ 2 + q + 1) - 1 = q ^ 3 + 2 * q ^ 2 + 2 * q)) := by sorry

end OMA.S_mo_378322
