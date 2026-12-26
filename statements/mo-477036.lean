import Mathlib

/-!
# Pushout of Schemes along Closed Embeddings and Derived Categories of Coherent Sheaves (MathOverflow 477036)

Source: https://mathoverflow.net/questions/477036

Given two closed embeddings of schemes `Z → X` and `Z → Y`, their scheme pushout `X ⊔_Z Y`
exists (Ferrand gluing). MathOverflow 477036 asks whether the induced diagram of bounded
derived categories of coherent sheaves under direct image functors is a pushout diagram of
small stable `∞`-categories.

In the affine case `X = Spec A`, `Y = Spec B`, `Z = Spec C` with surjective ring homomorphisms
`f : A →+* C` and `g : B →+* C`, the pushout scheme is `Spec (A ×_C B)` where
`R = A ×_C B = {(a, b) ∈ A × B | f a = g b}`. We formalize three core structural results
governing this diagram:

1. **Affine Ferrand Pushout & Mayer-Vietoris Sequence**:
   - The projections `π_A : R →+* A`, `π_B : R →+* B` are surjective (closed embeddings) and
     satisfy `f ∘ π_A = g ∘ π_B`.
   - `R` satisfies the universal property of the pullback in commutative rings (pushout of
     affine schemes).
   - The closed-subscheme ideals `I = ker π_A`, `J = ker π_B`, `K = ker (f ∘ π_A)` satisfy
     `I ⊓ J = ⊥`, `I * J = ⊥`, and `I ⊔ J = K`.
   - The Mayer-Vietoris sequence `0 → R → A × B → C → 0` is exact and `R`-linear.

2. **Direct Image Functors, Essential Image Overlap, and Canonical 2-Step Generation**:
   - Direct image (restriction of scalars along a surjective ring homomorphism) is fully
     faithful: every `R`-linear map between `A`-modules is `A`-linear.
   - An `R`-module `M` is annihilated by both `I` and `J` if and only if it is annihilated by
     `K`, in which case it carries a unique `C`-module structure inducing its `R`-action via
     `π_C = f ∘ π_A`.
   - Every `R`-module `M` sits in a canonical short exact sequence `0 → I • ⊤ → M → M ⧸ (I • ⊤) → 0`
     where `I • ⊤` carries a unique `B`-module structure compatible with `π_B` (in the essential
     image of `i_{Y*}`) and `M ⧸ (I • ⊤)` carries a unique `A`-module structure compatible with
     `π_A` (in the essential image of `i_{X*}`).

3. **Unbounded Tor Obstruction for `D^b(Coh)` on the Nodal Pushout `𝔸¹_k ⊔_{0} 𝔸¹_k`**:
   - For any field `k`, let `R = k[x] ×_k k[y]` be the coordinate ring of the union of two
     affine lines glued at the origin (`ev_0 : k[t] →+* k`).
   - The 2-periodic free `R`-module complex `⋯ → R →[·(x,0)] R →[·(0,y)] R →[π_A] k[x] → 0`
     is an exact free resolution of `i_{X*} 𝒪_X`.
   - Base-changing to `Z = Spec k` makes every differential vanish, giving
     `H_n(F_• ⊗_R k) ≃ₗ[k] k` (nonzero in all degrees `n : ℕ`).
   - Base-changing to `Y = Spec k[y]` gives `H_{2m}(F_• ⊗_R k[y]) ≃ₗ[k] k` (unbounded
     non-vanishing Tor in all even degrees) and `H_{2m+1}(F_• ⊗_R k[y]) = 0` in all odd degrees.
-/

namespace OMA.S_mo_477036

section AffinePushout

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- The fiber product ring `A ×_C B` representing the affine Ferrand pushout
`Spec A ⊔_{Spec C} Spec B`. -/
def FiberRing (f : A →+* C) (g : B →+* C) : Subring (A × B) where
  carrier := { p | f p.1 = g p.2 }
  mul_mem' {p q} hp hq := by
    change f p.1 = g p.2 at hp
    change f q.1 = g q.2 at hq
    change f (p.1 * q.1) = g (p.2 * q.2)
    rw [map_mul, map_mul, hp, hq]
  one_mem' := by change f 1 = g 1; simp
  add_mem' {p q} hp hq := by
    change f p.1 = g p.2 at hp
    change f q.1 = g q.2 at hq
    change f (p.1 + q.1) = g (p.2 + q.2)
    rw [map_add, map_add, hp, hq]
  zero_mem' := by change f 0 = g 0; simp
  neg_mem' {p} hp := by
    change f p.1 = g p.2 at hp
    change f (-p.1) = g (-p.2)
    rw [map_neg, map_neg, hp]

/-- First projection `π_A : A ×_C B →+* A`. -/
def projA (f : A →+* C) (g : B →+* C) : FiberRing f g →+* A :=
  (RingHom.fst A B).comp (FiberRing f g).subtype

/-- Second projection `π_B : A ×_C B →+* B`. -/
def projB (f : A →+* C) (g : B →+* C) : FiberRing f g →+* B :=
  (RingHom.snd A B).comp (FiberRing f g).subtype

/-- Composite map `π_C = f ∘ π_A : A ×_C B →+* C`. -/
def projC (f : A →+* C) (g : B →+* C) : FiberRing f g →+* C :=
  f.comp (projA f g)

/-- The closed-subscheme ideal `I = ker π_A` of `X` in `X ⊔_Z Y`. -/
def idealA (f : A →+* C) (g : B →+* C) : Ideal (FiberRing f g) :=
  RingHom.ker (projA f g)

/-- The closed-subscheme ideal `J = ker π_B` of `Y` in `X ⊔_Z Y`. -/
def idealB (f : A →+* C) (g : B →+* C) : Ideal (FiberRing f g) :=
  RingHom.ker (projB f g)

/-- The closed-subscheme ideal `K = ker π_C` of `Z` in `X ⊔_Z Y`. -/
def idealC (f : A →+* C) (g : B →+* C) : Ideal (FiberRing f g) :=
  RingHom.ker (projC f g)

/-- An `R`-module `M` descends along `π : R →+* S` if there exists a unique `S`-module
structure on `M` whose restriction along `π` agrees with the given `R`-module structure. -/
def UniqueDescendedModule {R S M : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (π : R →+* S) : Prop :=
  ∃! inst : Module S M, ∀ (r : R) (m : M), @SMul.smul S M inst.toSMul (π r) m = r • m

end AffinePushout

section NodalResolution

variable (k : Type) [Field k]

/-- Evaluation at `0 : k` on `k[t]`, defining the closed immersion `Spec k ↪ 𝔸¹_k`. -/
noncomputable def ev0 : Polynomial k →+* k :=
  Polynomial.evalRingHom (0 : k)

/-- The coordinate ring `k[x] ×_k k[y]` of the nodal union `𝔸¹_k ⊔_{0} 𝔸¹_k`. -/
noncomputable abbrev NodalRing : Type :=
  FiberRing (ev0 k) (ev0 k)

/-- The coordinate `u = (x, 0) ∈ k[x] ×_k k[y]`. -/
noncomputable def nodalX : NodalRing k :=
  ⟨(Polynomial.X, 0), by change ev0 k Polynomial.X = ev0 k 0; simp [ev0]⟩

/-- The coordinate `v = (0, y) ∈ k[x] ×_k k[y]`. -/
noncomputable def nodalY : NodalRing k :=
  ⟨(0, Polynomial.X), by change ev0 k 0 = ev0 k Polynomial.X; simp [ev0]⟩

/-- The 2-periodic differential `d_{n+1} : R →ₗ[R] R` of the minimal free resolution of
`i_{X*} 𝒪_X = k[x]` over `R = k[x] ×_k k[y]`: `d_{2m+1} = ·(0, y)` and `d_{2m+2} = ·(x, 0)`. -/
noncomputable def nodalDiff (n : ℕ) : NodalRing k →ₗ[NodalRing k] NodalRing k :=
  LinearMap.mulLeft (NodalRing k) (if Even n then nodalY k else nodalX k)

/-- Base-changed differential `d_{n+1} ⊗_R k : k →ₗ[k] k` on `Z = Spec k`. -/
noncomputable def nodalDiffC (n : ℕ) : k →ₗ[k] k :=
  LinearMap.mulLeft k (projC (ev0 k) (ev0 k) (if Even n then nodalY k else nodalX k))

/-- Base-changed differential `d_{n+1} ⊗_R k[y] : k[y] →ₗ[k] k[y]` on `Y = Spec k[y]`
(viewed as a `k`-linear map). -/
noncomputable def nodalDiffB (n : ℕ) : Polynomial k →ₗ[k] Polynomial k :=
  (LinearMap.mulLeft (Polynomial k)
    (projB (ev0 k) (ev0 k) (if Even n then nodalY k else nodalX k))).restrictScalars k

/-- The `n`-th outgoing differential `d_n` of a chain complex indexed by `ℕ`, with `d_0 = 0`. -/
noncomputable def chainOut {M : Type} [AddCommGroup M] [Module k M]
    (d : ℕ → M →ₗ[k] M) : ℕ → M →ₗ[k] M
  | 0 => 0
  | n + 1 => d n

/-- The `n`-th homology module `ker(d_n) ⧸ im(d_{n+1})` (with `d_0 = 0`) of a chain complex
of `k`-vector spaces with constant term `M` and differentials `d_n = chainOut k d n`. -/
noncomputable abbrev HomologyAt {M : Type} [AddCommGroup M] [Module k M]
    (d : ℕ → M →ₗ[k] M) (n : ℕ) : Type :=
  LinearMap.ker (chainOut k d n) ⧸
    (LinearMap.range (d n)).comap (LinearMap.ker (chainOut k d n)).subtype

end NodalResolution

theorem main :
    -- Part 1: Affine Ferrand pushout `R = A ×_C B` and Mayer-Vietoris exact sequence
    (∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
      (f : A →+* C) (g : B →+* C),
      Function.Surjective f → Function.Surjective g →
      Function.Surjective (projA f g) ∧
      Function.Surjective (projB f g) ∧
      f.comp (projA f g) = g.comp (projB f g) ∧
      (∀ (T : Type) [CommRing T] (φ : T →+* A) (ψ : T →+* B),
        f.comp φ = g.comp ψ →
        ∃! θ : T →+* FiberRing f g, (projA f g).comp θ = φ ∧ (projB f g).comp θ = ψ) ∧
      (idealA f g ⊓ idealB f g = ⊥ ∧
       idealA f g * idealB f g = ⊥ ∧
       idealA f g ⊔ idealB f g = idealC f g) ∧
      (Function.Injective (fun r : FiberRing f g => r.1) ∧
       (∀ p : A × B, f p.1 - g p.2 = 0 ↔ ∃ r : FiberRing f g, r.1 = p) ∧
       Function.Surjective (fun p : A × B => f p.1 - g p.2) ∧
       (∀ (r : FiberRing f g) (p : A × B),
         f (r.1.1 * p.1) - g (r.1.2 * p.2) = projC f g r * (f p.1 - g p.2)))) ∧
    -- Part 2: Direct image full faithfulness, essential image overlap, and 2-step generation
    (∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
      (f : A →+* C) (g : B →+* C),
      Function.Surjective f → Function.Surjective g →
      -- (a) Full faithfulness of direct image along `π_A` (and `π_B`)
      (∀ (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
        (φ : M →+ N),
        (∀ (r : FiberRing f g) (m : M), φ (projA f g r • m) = projA f g r • φ m) →
        ∀ (a : A) (m : M), φ (a • m) = a • φ m) ∧
      -- (b) Overlap of essential images equals essential image of `i_{Z*}`
      (∀ (M : Type) [AddCommGroup M] [Module (FiberRing f g) M],
        ((∀ r ∈ idealA f g, ∀ m : M, r • m = 0) ∧ (∀ r ∈ idealB f g, ∀ m : M, r • m = 0)) ↔
          (∀ r ∈ idealC f g, ∀ m : M, r • m = 0)) ∧
      (∀ (M : Type) [AddCommGroup M] [Module (FiberRing f g) M],
        (∀ r ∈ idealC f g, ∀ m : M, r • m = 0) →
        UniqueDescendedModule (projC f g) (M := M)) ∧
      -- (c) Canonical 2-step generation of every `R`-module by `i_{Y*}` and `i_{X*}`
      (∀ (M : Type) [AddCommGroup M] [Module (FiberRing f g) M],
        let N : Submodule (FiberRing f g) M := idealA f g • ⊤
        (∀ r ∈ idealB f g, ∀ x : N, r • x = 0) ∧
        UniqueDescendedModule (projB f g) (M := N) ∧
        (∀ r ∈ idealA f g, ∀ x : M ⧸ N, r • x = 0) ∧
        UniqueDescendedModule (projA f g) (M := M ⧸ N) ∧
        Function.Injective N.subtype ∧
        Function.Surjective (Submodule.mkQ N) ∧
        LinearMap.ker (Submodule.mkQ N) = LinearMap.range N.subtype)) ∧
    -- Part 3: Explicit 2-periodic free resolution and unbounded Tor on `𝔸¹_k ⊔_{0} 𝔸¹_k`
    (∀ (k : Type) [Field k],
      -- (a) Exactness of the 2-periodic free resolution of `k[x]` over `k[x] ×_k k[y]`
      Function.Surjective (projA (ev0 k) (ev0 k)) ∧
      (∀ r : NodalRing k, projA (ev0 k) (ev0 k) r = 0 ↔ r ∈ LinearMap.range (nodalDiff k 0)) ∧
      (∀ n : ℕ, LinearMap.ker (nodalDiff k n) = LinearMap.range (nodalDiff k (n + 1))) ∧
      -- (b) Unbounded `Tor_n^R(k[x], k) ≃ k` for every `n : ℕ`
      (∀ n : ℕ, Nonempty (HomologyAt k (nodalDiffC k) n ≃ₗ[k] k)) ∧
      -- (c) Unbounded `Tor_{2m}^R(k[x], k[y]) ≃ k` and vanishing `Tor_{2m+1}^R(k[x], k[y]) = 0`
      (∀ m : ℕ, Nonempty (HomologyAt k (nodalDiffB k) (2 * m) ≃ₗ[k] k)) ∧
      (∀ m : ℕ, Subsingleton (HomologyAt k (nodalDiffB k) (2 * m + 1)))) := by
  sorry

end OMA.S_mo_477036
