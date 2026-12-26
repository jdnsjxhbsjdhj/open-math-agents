import Mathlib

/-!
# Killing Čech H^1(X, O_X) by Frobenius and Artin-Schreier finite étale covers (MO 381952)

Source: https://mathoverflow.net/questions/381952
Claim lives in: the question body (paragraph 1: "On a smooth projective variety X over a finite
field, you can pullback any element in H^1(X, O_X) by a combination of Frobenius and finite etale
cover so it gets killed. ... Since this cohomology group is finite and Frobenius acts on it,
there is some n and m (m > n) such that F^{*n} α = F^{*m} α.") and comment [3] (explaining why
the same fails for higher degree when Frobenius acts bijectively on a nonzero cohomology group).

Conventions mapped to Mathlib:
- Over an `𝔽_p`-scheme `X : Scheme.{u}` (with `∀ W : X.Opens, CharP Γ(X, W) p`) and an open
  cover `U : I → X.Opens`, a Čech 1-cocycle `α` assigns `α i j : Γ(X, U i ⊓ U j)` satisfying
  `res₁₂ α_{ij} + res₂₃ α_{jl} = res₁₃ α_{il}` on triple overlaps `U i ⊓ U j ⊓ U l`.
- Two cocycles are cohomologous if their difference is a coboundary `resR (c j) - resL (c i)` for
  some `c : ∀ i, Γ(X, U i)`. The quotient carries the p-power Frobenius endomap
  `F (α)_{ij} = (α_{ij})^p`.
- For `c : R` in a commutative `𝔽_p`-algebra `R` and `k ≥ 1`, the Artin-Schreier algebra is
  `AS p k c = AdjoinRoot (X ^ (p ^ k) - X - C c)`.

Statement:
For any prime `p` (`Fact p.Prime`) and universe `u`:
1. **Local Artin-Schreier covers are finite, free of rank `p^k`, étale, and surjective:**
   For every commutative `𝔽_p`-algebra `R : Type u`, every `k ≥ 1`, and every `c : R`, the
   morphism `Spec.map (CommRingCat.ofHom (algebraMap R (AS p k c)))` satisfies `IsFinite`,
   `Etale`, and `Function.Surjective` on underlying spaces, and `AS p k c` is a free finite
   `R`-module with `Module.finrank R (AS p k c) = p ^ k` (for nontrivial `R`).
2. **Killing Čech `H^1(X, O_X)` via Frobenius and an Artin-Schreier finite étale descent datum:**
   For every `𝔽_p`-scheme `X : Scheme.{u}`, every open cover `U : I → X.Opens` (`I : Type u`)
   with finite Čech `H^1`, and every Čech 1-cocycle `α`, there exist `n, k : ℕ` with `1 ≤ k`
   and `c : ∀ i, Γ(X, U i)` such that:
   - on every `U i ⊓ U j`, `(α i j)^(p^(n+k)) - (α i j)^(p^n) = resR (c j) - resL (c i)`;
   - for every `i`, `Spec (CommRingCat.of (AS p k (c i))) ⟶ Spec Γ(X, U i)` is `IsFinite`,
     `Etale`, and surjective;
   - on every `U i ⊓ U j`, there is a `Γ(X, U i ⊓ U j)`-algebra isomorphism
     `φ i j : AS p k (resR (c j)) ≃ₐ AS p k (resL (c i))` sending `root` to
     `root + algebraMap _ _ ((α i j)^(p^n))`, so `φ i j root - root` equals the pullback of
     `(α i j)^(p^n)` (a Čech 1-coboundary);
   - on every `U i`, `φ i i` is the identity (`φ i i root = root`), and on every triple overlap
     `U i ⊓ U j ⊓ U l`, the shifted cocycle satisfies `res₁₃ β_{il} = res₁₂ β_{ij} + res₂₃ β_{jl}`
     (hence the induced transition isomorphisms on triple overlaps satisfy the cocycle identity).
3. **Obstruction for bijective Frobenius (comment [3]):**
   For any `V : Type u`, any bijective `f : V → V` with `f z = z`, and any `v ≠ z`, no iterate
   `f^[n] v` equals `z`.

What is not stated:
This formalizes the local scheme-theoretic properties (`IsFinite`, `Etale`, `Surjective`) and
the Artin-Schreier descent datum killing `F^n [α]` in Čech `H^1(X, O_X)`, together with the
bijective-Frobenius obstruction. It does not glue the charts into a single global scheme object
or settle whether an ordinary Calabi-Yau hypersurface over a finite field is simply connected.

Credit: @yhay81
-/

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace OMA.S_mo_381952

noncomputable abbrev asPoly (p k : ℕ) {R : Type u} [CommRing R] (c : R) : Polynomial R :=
  X ^ (p ^ k) - X - C c

noncomputable abbrev AS (p k : ℕ) {R : Type u} [CommRing R] (c : R) : Type u :=
  AdjoinRoot (asPoly p k c)

noncomputable abbrev resL {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) (i j : I) :
    Γ(X, U i) ⟶ Γ(X, U i ⊓ U j) :=
  X.presheaf.map (homOfLE inf_le_left).op

noncomputable abbrev resR {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) (i j : I) :
    Γ(X, U j) ⟶ Γ(X, U i ⊓ U j) :=
  X.presheaf.map (homOfLE inf_le_right).op

noncomputable abbrev res12 {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) (i j l : I) :
    Γ(X, U i ⊓ U j) ⟶ Γ(X, U i ⊓ U j ⊓ U l) :=
  X.presheaf.map (homOfLE inf_le_left).op

noncomputable abbrev res23 {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) (i j l : I) :
    Γ(X, U j ⊓ U l) ⟶ Γ(X, U i ⊓ U j ⊓ U l) :=
  X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op

noncomputable abbrev res13 {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) (i j l : I) :
    Γ(X, U i ⊓ U l) ⟶ Γ(X, U i ⊓ U j ⊓ U l) :=
  X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op

abbrev IsCocycle {X : Scheme.{u}} {I : Type u} (U : I → X.Opens)
    (α : ∀ i j : I, Γ(X, U i ⊓ U j)) : Prop :=
  ∀ i j l : I, res12 U i j l (α i j) + res23 U i j l (α j l) = res13 U i j l (α i l)

theorem main : ∀ (p : ℕ) [Fact p.Prime], (∀ (R : Type u) [CommRing R] [CharP R p] (k : ℕ), 1 ≤ k → ∀ (c : R), IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (AS p k c)))) ∧ Etale (Spec.map (CommRingCat.ofHom (algebraMap R (AS p k c)))) ∧ Function.Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (AS p k c)))).base ∧ Module.Free R (AS p k c) ∧ Module.Finite R (AS p k c) ∧ (Nontrivial R → Module.finrank R (AS p k c) = p ^ k)) ∧ (∀ {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) (_ : ∀ W : X.Opens, CharP Γ(X, W) p) (α : ∀ i j : I, Γ(X, U i ⊓ U j)), IsCocycle U α → Finite (Quot (fun (x y : { β : ∀ i j : I, Γ(X, U i ⊓ U j) // IsCocycle U β }) => ∃ c : ∀ i : I, Γ(X, U i), ∀ i j : I, x.1 i j - y.1 i j = resR U i j (c j) - resL U i j (c i))) → ∃ (n k : ℕ) (_ : 1 ≤ k) (c : ∀ i : I, Γ(X, U i)), (∀ i : I, IsFinite (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U i) (AS p k (c i))))) ∧ Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U i) (AS p k (c i))))) ∧ Function.Surjective (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U i) (AS p k (c i))))).base) ∧ (∀ i j : I, (α i j) ^ (p ^ (n + k)) - (α i j) ^ (p ^ n) = resR U i j (c j) - resL U i j (c i)) ∧ (∃ φ : ∀ i j : I, AS p k (resR U i j (c j)) ≃ₐ[Γ(X, U i ⊓ U j)] AS p k (resL U i j (c i)), (∀ i j : I, φ i j (AdjoinRoot.root _) = AdjoinRoot.root _ + algebraMap Γ(X, U i ⊓ U j) _ ((α i j) ^ (p ^ n))) ∧ (∀ i j : I, φ i j (AdjoinRoot.root _) - AdjoinRoot.root _ = algebraMap Γ(X, U i ⊓ U j) _ ((α i j) ^ (p ^ n))) ∧ (∀ i : I, φ i i (AdjoinRoot.root _) = AdjoinRoot.root _) ∧ (∀ i j l : I, res13 U i j l ((α i l) ^ (p ^ n)) = res12 U i j l ((α i j) ^ (p ^ n)) + res23 U i j l ((α j l) ^ (p ^ n))))) ∧ (∀ {V : Type u} (f : V → V) (z : V), Function.Bijective f → f z = z → ∀ v : V, v ≠ z → ∀ n : ℕ, f^[n] v ≠ z) := by sorry

end OMA.S_mo_381952
