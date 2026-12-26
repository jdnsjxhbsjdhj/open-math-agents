import Mathlib

/-!
# Derived Moduli Functor of Points for Principal Opens, `G_m`, `GL_r`, and Nilpotent Thickenings

Source: https://mathoverflow.net/questions/486410/the-derived-moduli-problem-associated-to-a-classical-moduli-problem

Given a classical moduli functor / stack `X` over a commutative ring `k`, the question asks how
to describe `X(A)` explicitly when `A` is an animated (simplicial commutative) `k`-algebra,
highlighting in particular the pullback description `G_m(A) ≃ GL₁(A) ≃ A ×_{π₀ A} (π₀ A)ˣ`,
affine space `𝔸ⁿ`, projective space `ℙⁿ` (unimodular / invertible quotients), and the equivariant
action `[𝔸ⁿ / G_m]`.

We formalize the simplicial commutative algebra model (`SimplicialCommAlgebra k`) of animated
`k`-algebras and prove:

1. **Homotopy ring `π₀(A)` and canonical augmentation**: For every simplicial commutative
   `k`-algebra `A`, the image of `d₀ - d₁ : A₁ → A₀` is an ideal of `A₀`, giving the commutative
   `k`-algebra `π₀(A) = A₀ / I₀(A)`. For every simplicial degree `m`, all vertex restrictions
   `A_m → A_0 → π₀(A)` coincide, yielding a canonical simplicial augmentation `ε : A_• → const(π₀ A)`.
2. **Pullback description of derived principal opens `D(f)^{der}(A)` (including `G_m = GL₁` and `GL_r`)**:
   For every polynomial `f ∈ k[X₁, ..., Xₙ]` and every simplicial commutative `k`-algebra `A`:
   - `D(f)^{der}(A)_m := {x ∈ (A_m)ⁿ | IsUnit (eval (π₀ ∘ x) f)}` is a simplicial subset of `A^n`
     satisfying the exact pullback property `D(f)^{der}(A)_m ≃ (A_m)ⁿ ×_{(π₀ A)ⁿ} D(f)(π₀ A)`;
   - `D(f)^{der}(A)` is a union of connected components of `A^n`, with
     `π₀(D(f)^{der}(A)) ≃ D(f)(π₀ A) ≃ AlgHom k (Localization.Away f) (π₀ A)`;
   - On constant simplicial `k`-algebras `const(R)`, `D(f)^{der}(const R)_m = D(f)(R)`.
3. **Derived `G_m = GL₁(A)` as a simplicial monoid acting on `𝔸ⁿ(A)`**:
   Specializing to `f = X₀` gives `GL₁(A)_m = {x ∈ A_m | IsUnit (ε_m x)}`, a simplicial submonoid
   of `(A, ·)` containing the strict unit group `Aˣ`, with `π₀(GL₁(A)) ≃ (π₀ A)ˣ`, acting
   simplicially on `A^n` (and preserving the unimodular locus for `[𝔸ⁿ / G_m]` and `ℙ^{n-1}`).
4. **Exact pullback & unimodular lifting for nilpotent thickenings `A → A / I`**:
   For any commutative `k`-algebra `A` and ideal `I` consisting of nilpotent elements:
   - `Aˣ`, `GL_r(A)`, and `D(f)(A)` are exact pullbacks along `A → A / I`;
   - A tuple `(a₀, ..., aₙ) ∈ A^{n+1}` is unimodular (generates `(1)_A`, defining a point of `ℙⁿ(A)`)
     iff its reduction modulo `I` is unimodular in `(A / I)^{n+1}`.
-/

namespace OMA.S_mo_486410

/-- A simplicial commutative `k`-algebra: a contravariant functor from the simplex category `Δ`
(objects `Fin (n + 1)`, order-preserving maps `→o`) to commutative `k`-algebras. -/
structure SimplicialCommAlgebra (k : Type) [CommRing k] where
  obj : ℕ → Type
  commRing : ∀ n, CommRing (obj n)
  algebra : ∀ n, @Algebra k (obj n) _ (commRing n).toSemiring
  map : ∀ {m n : ℕ}, (Fin (n + 1) →o Fin (m + 1)) →
    @AlgHom k (obj m) (obj n) _ (commRing m).toSemiring (commRing n).toSemiring
      (algebra m) (algebra n)
  map_id : ∀ (m : ℕ) (x : obj m), map OrderHom.id x = x
  map_comp : ∀ {l m n : ℕ} (θ : Fin (n + 1) →o Fin (m + 1)) (η : Fin (m + 1) →o Fin (l + 1))
    (x : obj l), map (η.comp θ) x = map θ (map η x)

instance instCommRingObj {k : Type} [CommRing k] (A : SimplicialCommAlgebra k) (n : ℕ) :
    CommRing (A.obj n) := A.commRing n

instance instAlgebraObj {k : Type} [CommRing k] (A : SimplicialCommAlgebra k) (n : ℕ) :
    Algebra k (A.obj n) := A.algebra n

/-- Vertex map `0 ↦ i` from `Δ⁰` into `Δᵐ`. -/
def simplexVertex (m : ℕ) (i : Fin (m + 1)) : Fin 1 →o Fin (m + 1) where
  toFun := fun _ => i
  monotone' := fun _ _ _ => le_rfl

/-- Face map `d₀ : Δ⁰ → Δ¹` (`0 ↦ 1`). -/
def face0 : Fin 1 →o Fin 2 := simplexVertex 1 1

/-- Face map `d₁ : Δ⁰ → Δ¹` (`0 ↦ 0`). -/
def face1 : Fin 1 →o Fin 2 := simplexVertex 1 0

/-- Degeneracy map `s₀ : Δ¹ → Δ⁰` (`_ ↦ 0`). -/
def degen0 : Fin 2 →o Fin 1 where
  toFun := fun _ => 0
  monotone' := fun _ _ _ => le_rfl

/-- The constant (discrete) simplicial commutative `k`-algebra associated to a `k`-algebra `R`. -/
def constSimplicialAlgebra (k : Type) [CommRing k] (R : Type) [CommRing R] [Algebra k R] :
    SimplicialCommAlgebra k where
  obj := fun _ => R
  commRing := fun _ => inferInstance
  algebra := fun _ => inferInstance
  map := fun _ => AlgHom.id k R
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The homotopy ideal `I₀(A) = im(d₀ - d₁) ⊆ A₀` of a simplicial commutative `k`-algebra `A`. -/
def pi0Ideal {k : Type} [CommRing k] (A : SimplicialCommAlgebra k) : Ideal (A.obj 0) where
  carrier := {x : A.obj 0 | ∃ y : A.obj 1, A.map face0 y - A.map face1 y = x}
  add_mem' := by
    rintro a b ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    refine ⟨y₁ + y₂, ?_⟩
    simp only [map_add]
    ring
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨y, rfl⟩
    refine ⟨A.map degen0 c * y, ?_⟩
    have h0 : degen0.comp face0 = OrderHom.id := by
      ext i; fin_cases i; rfl
    have h1 : degen0.comp face1 = OrderHom.id := by
      ext i; fin_cases i; rfl
    have hm0 : A.map face0 (A.map degen0 c) = c := by
      rw [← A.map_comp, h0, A.map_id]
    have hm1 : A.map face1 (A.map degen0 c) = c := by
      rw [← A.map_comp, h1, A.map_id]
    simp only [map_mul, hm0, hm1, smul_eq_mul]
    ring

/-- The `k`-algebra `π₀(A) = A₀ / I₀(A)` of connected components of `A`. -/
abbrev Pi0 {k : Type} [CommRing k] (A : SimplicialCommAlgebra k) : Type :=
  A.obj 0 ⧸ pi0Ideal A

/-- Canonical `k`-algebra augmentation `ε_m : A_m →ₐ[k] π₀(A)` via the `0`-th vertex. -/
noncomputable def pi0Aug {k : Type} [CommRing k] (A : SimplicialCommAlgebra k) (m : ℕ) :
    A.obj m →ₐ[k] Pi0 A :=
  (Ideal.Quotient.mkₐ k (pi0Ideal A)).comp (A.map (simplexVertex m 0))

/-- Classical principal open `D(f)(R) = {x ∈ Rⁿ | IsUnit (aeval x f)}` for `f ∈ k[X₁, ..., Xₙ]`. -/
def classicalOpen {k : Type} [CommRing k] {n : ℕ} (f : MvPolynomial (Fin n) k)
    (R : Type) [CommRing R] [Algebra k R] : Set (Fin n → R) :=
  {x | IsUnit (MvPolynomial.aeval x f)}

/-- Derived principal open `D(f)^{der}(A)_m` on a simplicial commutative `k`-algebra `A`:
the pullback of `D(f)(π₀ A) ⊆ (π₀ A)ⁿ` along `ε_m : (A_m)ⁿ → (π₀ A)ⁿ`. -/
def derivedOpen {k : Type} [CommRing k] {n : ℕ} (f : MvPolynomial (Fin n) k)
    (A : SimplicialCommAlgebra k) (m : ℕ) : Set (Fin n → A.obj m) :=
  {x | (fun i => pi0Aug A m (x i)) ∈ classicalOpen f (Pi0 A)}

/-- Derived multiplicative group `GL₁(A)_m = {x ∈ A_m | IsUnit (ε_m x)}` (i.e., `D(X₀)^{der}(A)`). -/
def derivedGL1 {k : Type} [CommRing k] (A : SimplicialCommAlgebra k) (m : ℕ) : Set (A.obj m) :=
  {x | IsUnit (pi0Aug A m x)}

/-- Simplicial `0`-simplex homotopy relation on a simplicial subset `S_• ⊆ (A_•)ⁿ`. -/
def simplicialRel {k : Type} [CommRing k] {n : ℕ} (A : SimplicialCommAlgebra k)
    (S : ∀ m, Set (Fin n → A.obj m)) (x y : S 0) : Prop :=
  ∃ h ∈ S 1, (fun i => A.map face1 (h i)) = x.1 ∧ (fun i => A.map face0 (h i)) = y.1

/-- Unimodular rows `U_{n+1}(R) ⊆ R^{n+1}` (tuples generating the unit ideal, parametrizing
invertible quotients `R^{n+1} ↠ R` / points of `ℙⁿ` over affine schemes). -/
def unimodular {R : Type} [CommRing R] (n : ℕ) : Set (Fin (n + 1) → R) :=
  {a | ∃ b : Fin (n + 1) → R, ∑ i : Fin (n + 1), a i * b i = 1}

theorem main :
    -- 1. Vertex-independence of `π₀` augmentation: `ε_m` commutes with ALL simplex maps `θ`
    (∀ (k : Type) [CommRing k] (A : SimplicialCommAlgebra k)
      (m n : ℕ) (θ : Fin (n + 1) →o Fin (m + 1)) (x : A.obj m),
      pi0Aug A n (A.map θ x) = pi0Aug A m x) ∧
    -- 2. Derived principal opens `D(f)^{der}(A)` are simplicial subsets, unions of connected
    --    components, have `π₀(D(f)^{der}(A)) ≃ D(f)(π₀ A) ≃ AlgHom k (Localization.Away f) (π₀ A)`,
    --    and agree with classical `D(f)(R)` on constant simplicial algebras `const(R)`.
    (∀ (k : Type) [CommRing k] (n : ℕ) (f : MvPolynomial (Fin n) k) (A : SimplicialCommAlgebra k),
      -- (a) Closed under all simplicial structure maps
      (∀ {m l : ℕ} (θ : Fin (l + 1) →o Fin (m + 1)) (x : Fin n → A.obj m),
        x ∈ derivedOpen f A m → (fun i => A.map θ (x i)) ∈ derivedOpen f A l) ∧
      -- (b) Union of connected components: any edge in `A^n` starting in `D(f)^{der}` lies in `D(f)^{der}`
      (∀ (h : Fin n → A.obj 1),
        (fun i => A.map face1 (h i)) ∈ derivedOpen f A 0 → h ∈ derivedOpen f A 1) ∧
      -- (c) Homotopy relation on `D(f)^{der}(A)_0` is an equivalence relation matching `π₀`-equality
      (∀ (x y : derivedOpen f A 0),
        simplicialRel A (derivedOpen f A) x y ↔
          (fun i => pi0Aug A 0 (x.1 i)) = (fun i => pi0Aug A 0 (y.1 i))) ∧
      -- (d) Exact bijection `D(f)(π₀ A) ≃ AlgHom k (Localization.Away f) (π₀ A)`
      Nonempty (classicalOpen f (Pi0 A) ≃ (Localization.Away f →ₐ[k] Pi0 A))) ∧
    (∀ (k : Type) [CommRing k] (n : ℕ) (f : MvPolynomial (Fin n) k)
      (R : Type) [CommRing R] [Algebra k R] (m : ℕ) (x : Fin n → R),
      x ∈ derivedOpen f (constSimplicialAlgebra k R) m ↔ x ∈ classicalOpen f R) ∧
    -- 3. Derived `G_m = GL₁(A)` is a simplicial submonoid containing strict units, with
    --    exact pullback characterization and equivariant action on `𝔸ⁿ(A)`
    (∀ (k : Type) [CommRing k] (A : SimplicialCommAlgebra k),
      (∀ m, (1 : A.obj m) ∈ derivedGL1 A m) ∧
      (∀ m (x y : A.obj m), x ∈ derivedGL1 A m → y ∈ derivedGL1 A m → x * y ∈ derivedGL1 A m) ∧
      (∀ m (x : A.obj m), IsUnit x → x ∈ derivedGL1 A m) ∧
      (∀ {m l : ℕ} (θ : Fin (l + 1) →o Fin (m + 1)) (x : A.obj m),
        x ∈ derivedGL1 A m → A.map θ x ∈ derivedGL1 A l) ∧
      (∀ m (u : A.obj m) (n : ℕ) (a : Fin (n + 1) → A.obj m),
        u ∈ derivedGL1 A m →
        ((fun i => pi0Aug A m (u * a i)) ∈ unimodular n ↔
          (fun i => pi0Aug A m (a i)) ∈ unimodular n))) ∧
    -- 4. Exact pullback and unimodular lifting under nilpotent thickenings `A → A / I`
    (∀ (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A] (I : Ideal A),
      (∀ z ∈ I, IsNilpotent z) →
      (∀ x : A, IsUnit x ↔ IsUnit (Ideal.Quotient.mk I x)) ∧
      (∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) A),
        IsUnit M ↔ IsUnit (M.map (Ideal.Quotient.mk I))) ∧
      (∀ (n : ℕ) (f : MvPolynomial (Fin n) k) (x : Fin n → A),
        x ∈ classicalOpen f A ↔
          (fun i => Ideal.Quotient.mk I (x i)) ∈ classicalOpen f (A ⧸ I)) ∧
      (∀ (n : ℕ) (a : Fin (n + 1) → A),
        a ∈ unimodular n ↔ (fun i => Ideal.Quotient.mk I (a i)) ∈ unimodular n)) := by
  sorry

end OMA.S_mo_486410
