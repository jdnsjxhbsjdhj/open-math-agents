import Mathlib

/-!
# Extension of closed (1, 1)-forms

Source: https://mathoverflow.net/questions/406136

We formalize three core structural theorems directly addressing the extension problem for closed
`(1, 1)`-forms from a closed complex submanifold `S ⊂ X` to a neighborhood `U` of `S` in a
compact Kähler manifold `X`:
1. **Kähler `∂∂̄`-Lemma Reduction & Holomorphic Retraction Extension**:
   In any morphism `ρ : A_U → A_S` of Dolbeault `(∂, ∂̄)`-bicomplexes with surjective `ρ^{0,0}`
   (smooth function extension) where `A_S` satisfies the Kähler `∂∂̄`-lemma on `(1, 1)`-forms,
   a `d`-closed `(1, 1)`-form `α` on `S` extends to a `d`-closed `(1, 1)`-form `β` on `U` with
   `[ρ(β)] = [α]` in `H^{1,1}_{∂̄}(S)` if and only if it extends to a `d`-closed `(1, 1)`-form
   `β̃` on `U` with exact restriction `ρ(β̃) = α`. Whenever `ρ` admits a bicomplex section (e.g.
   a holomorphic retraction `U → S`), every `d`-closed `(1, 1)`-form extends.
2. **Cohomological Extension Obstruction (Griffiths–Arapura Mechanism) & Non-Vanishing Example**:
   For any short exact sequence of `ℂ`-cochain complexes `0 → K• → E• → Q• → 0`, a `1`-cocycle
   `c ∈ ker(d_Q^1)` lifts to a `1`-cocycle `b ∈ ker(d_E^1)` with `[π¹(b)] = [c]` in `H¹(Q•)`
   if and only if its connecting obstruction in `H²(K•)` vanishes; moreover, there exists an
   explicit finite-dimensional short exact sequence of `ℂ`-cochain complexes with a `1`-cocycle
   whose obstruction is nonzero (so no cohomological extension exists).
3. **Hermitian and Kähler `(1, 1)`-Form Extension on Complex Subspaces (Flat Tori)**:
   For any complex subspace `W ≤ ℂⁿ`, every sesquilinear (resp. Hermitian, resp. positive-definite
   Hermitian / Kähler) `(1, 1)`-form on `W` extends to a sesquilinear (resp. Hermitian, resp.
   Kähler) `(1, 1)`-form on `ℂⁿ`.
-/

namespace OMA.S_mo_406136

/-- A Dolbeault `(∂, ∂̄)`-bicomplex structure on a bigraded family of `ℂ`-vector spaces. -/
structure DolbeaultOps (A : ℕ → ℕ → Type)
    [∀ p q, AddCommGroup (A p q)] [∀ p q, Module ℂ (A p q)] where
  del : ∀ p q, A p q →ₗ[ℂ] A (p + 1) q
  delBar : ∀ p q, A p q →ₗ[ℂ] A p (q + 1)
  del_sq : ∀ p q (x : A p q), del (p + 1) q (del p q x) = 0
  delBar_sq : ∀ p q (x : A p q), delBar p (q + 1) (delBar p q x) = 0
  anticomm : ∀ p q (x : A p q),
    del p (q + 1) (delBar p q x) + delBar (p + 1) q (del p q x) = 0

/-- A morphism of Dolbeault bicomplexes (modeling pullback `ρ = i*` along `S ↪ U`). -/
structure DolbeaultHom {A B : ℕ → ℕ → Type}
    [∀ p q, AddCommGroup (A p q)] [∀ p q, Module ℂ (A p q)]
    [∀ p q, AddCommGroup (B p q)] [∀ p q, Module ℂ (B p q)]
    (dA : DolbeaultOps A) (dB : DolbeaultOps B) where
  map : ∀ p q, A p q →ₗ[ℂ] B p q
  comm_del : ∀ p q (x : A p q), map (p + 1) q (dA.del p q x) = dB.del p q (map p q x)
  comm_delBar : ∀ p q (x : A p q), map p (q + 1) (dA.delBar p q x) = dB.delBar p q (map p q x)

/-- A `(1, 1)`-form is `d`-closed iff it is both `∂`-closed and `∂̄`-closed. -/
def IsDClosed11 {A : ℕ → ℕ → Type}
    [∀ p q, AddCommGroup (A p q)] [∀ p q, Module ℂ (A p q)]
    (dA : DolbeaultOps A) (α : A 1 1) : Prop :=
  dA.del 1 1 α = 0 ∧ dA.delBar 1 1 α = 0

/-- Two `(1, 1)`-forms represent the same Dolbeault cohomology class in `H^{1,1}_{∂̄}` iff their
difference lies in `im(∂̄ : A^{1,0} → A^{1,1})`. -/
def IsDelBarCohomologous {A : ℕ → ℕ → Type}
    [∀ p q, AddCommGroup (A p q)] [∀ p q, Module ℂ (A p q)]
    (dA : DolbeaultOps A) (α β : A 1 1) : Prop :=
  ∃ γ : A 1 0, α - β = dA.delBar 1 0 γ

/-- The Kähler `∂∂̄`-lemma on `(1, 1)`-forms: every `d`-closed, `∂̄`-exact `(1, 1)`-form is
`∂∂̄`-exact. -/
def SatisfiesDelDelBar11 {A : ℕ → ℕ → Type}
    [∀ p q, AddCommGroup (A p q)] [∀ p q, Module ℂ (A p q)]
    (dA : DolbeaultOps A) : Prop :=
  ∀ α : A 1 1, IsDClosed11 dA α → (∃ γ : A 1 0, α = dA.delBar 1 0 γ) →
    ∃ f : A 0 0, α = dA.del 0 1 (dA.delBar 0 0 f)

/-- A `ℕ`-graded cochain complex of `ℂ`-vector spaces. -/
structure CochainOps (C : ℕ → Type)
    [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)] where
  d : ∀ n, C n →ₗ[ℂ] C (n + 1)
  d_sq : ∀ n (x : C n), d (n + 1) (d n x) = 0

/-- A cochain map between `ℕ`-graded cochain complexes of `ℂ`-vector spaces. -/
structure CochainHom {A B : ℕ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, Module ℂ (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module ℂ (B n)]
    (dA : CochainOps A) (dB : CochainOps B) where
  map : ∀ n, A n →ₗ[ℂ] B n
  comm : ∀ n (x : A n), map (n + 1) (dA.d n x) = dB.d n (map n x)

/-- Short exactness of `0 → K• → E• → Q• → 0` in every degree. -/
def IsShortExact {K E Q : ℕ → Type}
    [∀ n, AddCommGroup (K n)] [∀ n, Module ℂ (K n)]
    [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)]
    [∀ n, AddCommGroup (Q n)] [∀ n, Module ℂ (Q n)]
    {dK : CochainOps K} {dE : CochainOps E} {dQ : CochainOps Q}
    (ι : CochainHom dK dE) (π : CochainHom dE dQ) : Prop :=
  ∀ n, Function.Injective (ι.map n) ∧ Function.Surjective (π.map n) ∧
    ∀ x : E n, π.map n x = 0 ↔ ∃ k : K n, ι.map n k = x

/-- A sesquilinear `(1, 1)`-form on a `ℂ`-vector space `V` (linear in the first variable,
conjugate-linear in the second). -/
def IsSesquilinear {V : Type} [AddCommGroup V] [Module ℂ V] (α : V → V → ℂ) : Prop :=
  (∀ u v w, α (u + v) w = α u w + α v w) ∧
  (∀ (c : ℂ) u w, α (c • u) w = c * α u w) ∧
  (∀ u v w, α u (v + w) = α u v + α u w) ∧
  (∀ (c : ℂ) u w, α u (c • w) = starRingEnd ℂ c * α u w)

/-- A Hermitian `(1, 1)`-form on a `ℂ`-vector space `V`. -/
def IsHermitianForm {V : Type} [AddCommGroup V] [Module ℂ V] (α : V → V → ℂ) : Prop :=
  IsSesquilinear α ∧ ∀ u v, α v u = starRingEnd ℂ (α u v)

/-- A positive-definite Hermitian (Kähler) `(1, 1)`-form on a `ℂ`-vector space `V`. -/
def IsKahlerForm {V : Type} [AddCommGroup V] [Module ℂ V] (α : V → V → ℂ) : Prop :=
  IsHermitianForm α ∧ ∀ v, v ≠ 0 → 0 < (α v v).re

/-- Main theorem: Kähler `∂∂̄`-lemma reduction and retraction extension for closed `(1, 1)`-forms,
cohomological extension obstruction criterion with a non-vanishing finite-dimensional example,
and Hermitian/Kähler `(1, 1)`-form extension from arbitrary subspaces of `ℂⁿ`. -/
theorem main :
    (∀ (AU AS : ℕ → ℕ → Type)
      [∀ p q, AddCommGroup (AU p q)] [∀ p q, Module ℂ (AU p q)]
      [∀ p q, AddCommGroup (AS p q)] [∀ p q, Module ℂ (AS p q)]
      (dU : DolbeaultOps AU) (dS : DolbeaultOps AS)
      (ρ : DolbeaultHom dU dS),
      (Function.Surjective (ρ.map 0 0) → SatisfiesDelDelBar11 dS →
        ∀ α : AS 1 1, IsDClosed11 dS α →
          ((∃ β : AU 1 1, IsDClosed11 dU β ∧ IsDelBarCohomologous dS (ρ.map 1 1 β) α) ↔
            (∃ β : AU 1 1, IsDClosed11 dU β ∧ ρ.map 1 1 β = α))) ∧
      ((∃ σ : DolbeaultHom dS dU, ∀ p q (x : AS p q), ρ.map p q (σ.map p q x) = x) →
        ∀ α : AS 1 1, IsDClosed11 dS α →
          ∃ β : AU 1 1, IsDClosed11 dU β ∧ ρ.map 1 1 β = α)) ∧
    ((∀ (K E Q : ℕ → Type)
      [∀ n, AddCommGroup (K n)] [∀ n, Module ℂ (K n)]
      [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)]
      [∀ n, AddCommGroup (Q n)] [∀ n, Module ℂ (Q n)]
      (dK : CochainOps K) (dE : CochainOps E) (dQ : CochainOps Q)
      (ι : CochainHom dK dE) (π : CochainHom dE dQ),
      IsShortExact ι π →
      ∀ c : Q 1, dQ.d 1 c = 0 →
        ((∃ b : E 1, dE.d 1 b = 0 ∧ ∃ q : Q 0, π.map 1 b - c = dQ.d 0 q) ↔
          (∀ e : E 1, π.map 1 e = c → ∃ k : K 1, dE.d 1 e = ι.map 2 (dK.d 1 k)))) ∧
      (∃ (K E Q : ℕ → Type)
        (instKA : ∀ n, AddCommGroup (K n)) (instKM : ∀ n, Module ℂ (K n))
        (instEA : ∀ n, AddCommGroup (E n)) (instEM : ∀ n, Module ℂ (E n))
        (instQA : ∀ n, AddCommGroup (Q n)) (instQM : ∀ n, Module ℂ (Q n))
        (dK : @CochainOps K instKA instKM)
        (dE : @CochainOps E instEA instEM)
        (dQ : @CochainOps Q instQA instQM)
        (ι : @CochainHom K E instKA instKM instEA instEM dK dE)
        (π : @CochainHom E Q instEA instEM instQA instQM dE dQ)
        (c : Q 1),
        @IsShortExact K E Q instKA instKM instEA instEM instQA instQM dK dE dQ ι π ∧
        dQ.d 1 c = 0 ∧
        ¬ ∃ b : E 1, dE.d 1 b = 0 ∧ ∃ q : Q 0, π.map 1 b - c = dQ.d 0 q)) ∧
    (∀ (n : ℕ) (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (α : W → W → ℂ),
      (IsSesquilinear α → ∃ β : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℂ,
        IsSesquilinear β ∧ ∀ u v : W, β u.1 v.1 = α u v) ∧
      (IsHermitianForm α → ∃ β : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℂ,
        IsHermitianForm β ∧ ∀ u v : W, β u.1 v.1 = α u v) ∧
      (IsKahlerForm α → ∃ β : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℂ,
        IsKahlerForm β ∧ ∀ u v : W, β u.1 v.1 = α u v)) := by
  sorry

end OMA.S_mo_406136
