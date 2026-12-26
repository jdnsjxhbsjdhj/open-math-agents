import Mathlib

/-!
# Resolving the monoidal unit by a comonoid

Source: https://mathoverflow.net/questions/499408

Let `R` be an associative ring with identity, and let `𝒞` be the category of non-negatively graded
chain complexes of `R`-bimodules equipped with the monoidal structure `⊗_R` (whose monoidal unit `I`
is `R` concentrated in degree `0`) and the projective model structure identifying `R`-bimodules with
left `R ⊗_ℤ Rᵒᵖ`-modules (where weak equivalences are quasi-isomorphisms and fibrations are
degree-wise surjective maps). Does there always exist a cofibrant resolution `ε : P → I` such that
`P` is a comonoid in `(𝒞, ⊗_R, I)` and `ε` is a morphism of comonoids?
-/

namespace OMA.S_mo_499408

open scoped TensorProduct DirectSum

/-- The enveloping ring `R ⊗_ℤ Rᵒᵖ`, whose left modules are `R`-bimodules. -/
abbrev EnvelRing (R : Type) [Ring R] : Type :=
  R ⊗[ℤ] Rᵐᵒᵖ

/-- Left `R`-action `r · m = (r ⊗ 1) • m` on a left `R ⊗_ℤ Rᵒᵖ`-module. -/
def bimodLeft {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module (EnvelRing R) M]
    (r : R) (m : M) : M :=
  ((r ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ) : EnvelRing R)) • m

/-- Right `R`-action `m · r = (1 ⊗ rᵒᵖ) • m` on a left `R ⊗_ℤ Rᵒᵖ`-module. -/
def bimodRight {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module (EnvelRing R) M]
    (m : M) (r : R) : M :=
  (((1 : R) ⊗ₜ[ℤ] MulOpposite.op r : EnvelRing R)) • m

/-- The tensor product `M ⊗_R N` of two `R`-bimodules (left `R ⊗_ℤ Rᵒᵖ`-modules), formed as the
quotient of `M ⊗_ℤ N` by the balancing relations `(m · r) ⊗ n = m ⊗ (r · n)`. -/
abbrev BimodTensor (R : Type) [Ring R] (M N : Type) [AddCommGroup M] [AddCommGroup N]
    [Module (EnvelRing R) M] [Module (EnvelRing R) N] : Type :=
  (M ⊗[ℤ] N) ⧸
    Submodule.span ℤ
      {z : M ⊗[ℤ] N | ∃ (m : M) (r : R) (n : N),
        z = (bimodRight m r) ⊗ₜ[ℤ] n - m ⊗ₜ[ℤ] (bimodLeft r n)}

/-- The triple tensor product `M₁ ⊗_R M₂ ⊗_R M₃` of three `R`-bimodules, canonically identifying
`(M₁ ⊗_R M₂) ⊗_R M₃` and `M₁ ⊗_R (M₂ ⊗_R M₃)`. -/
abbrev BimodTensor3 (R : Type) [Ring R] (M₁ M₂ M₃ : Type)
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module (EnvelRing R) M₁] [Module (EnvelRing R) M₂] [Module (EnvelRing R) M₃] : Type :=
  ((M₁ ⊗[ℤ] M₂) ⊗[ℤ] M₃) ⧸
    Submodule.span ℤ
      {z : (M₁ ⊗[ℤ] M₂) ⊗[ℤ] M₃ |
        (∃ (a : M₁) (r : R) (b : M₂) (c : M₃),
          z = ((bimodRight a r) ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c - (a ⊗ₜ[ℤ] (bimodLeft r b)) ⊗ₜ[ℤ] c) ∨
        (∃ (a : M₁) (b : M₂) (r : R) (c : M₃),
          z = (a ⊗ₜ[ℤ] (bimodRight b r)) ⊗ₜ[ℤ] c - (a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] (bimodLeft r c))}

/-- A non-negatively graded chain complex of `R`-bimodules (left `R ⊗_ℤ Rᵒᵖ`-modules). -/
structure BimodComplex (R : Type) [Ring R] where
  X : ℕ → Type
  [addCommGroup : ∀ n, AddCommGroup (X n)]
  [envelModule : ∀ n, Module (EnvelRing R) (X n)]
  d : ∀ n, X (n + 1) →ₗ[EnvelRing R] X n
  d_comp_d : ∀ n (x : X (n + 2)), d n (d (n + 1) x) = 0

instance instAddCommGroupX {R : Type} [Ring R] (P : BimodComplex R) (n : ℕ) :
    AddCommGroup (P.X n) :=
  P.addCommGroup n

instance instEnvelModuleX {R : Type} [Ring R] (P : BimodComplex R) (n : ℕ) :
    Module (EnvelRing R) (P.X n) :=
  P.envelModule n

/-- Degree-`n` component `(P ⊗_R P)_n = ⨁_{p + q = n} (P_p ⊗_R P_q)` of the monoidal product. -/
abbrev TensorDeg {R : Type} [Ring R] (P : BimodComplex R) (n : ℕ) : Type :=
  ⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, BimodTensor R (P.X pq.1.1) (P.X pq.1.2)

/-- Pure tensor `a ⊗_R b ∈ (P ⊗_R P)_n` for `a ∈ P_p`, `b ∈ P_q`, `p + q = n`. -/
def pureTensor {R : Type} [Ring R] (P : BimodComplex R) {p q n : ℕ} (h : p + q = n)
    (a : P.X p) (b : P.X q) : TensorDeg P n :=
  DirectSum.lof ℤ {pq : ℕ × ℕ // pq.1 + pq.2 = n}
    (fun pq => BimodTensor R (P.X pq.1.1) (P.X pq.1.2))
    ⟨(p, q), h⟩ (Submodule.Quotient.mk (a ⊗ₜ[ℤ] b))

/-- Degree-`n` component `(P ⊗_R P ⊗_R P)_n = ⨁_{p + q + s = n} (P_p ⊗_R P_q ⊗_R P_s)`. -/
abbrev Tensor3Deg {R : Type} [Ring R] (P : BimodComplex R) (n : ℕ) : Type :=
  ⨁ t : {t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = n},
    BimodTensor3 R (P.X t.1.1) (P.X t.1.2.1) (P.X t.1.2.2)

/-- Pure triple tensor `a ⊗_R b ⊗_R c ∈ (P ⊗_R P ⊗_R P)_n` for `p + q + s = n`. -/
def pureTensor3 {R : Type} [Ring R] (P : BimodComplex R) {p q s n : ℕ} (h : p + q + s = n)
    (a : P.X p) (b : P.X q) (c : P.X s) : Tensor3Deg P n :=
  DirectSum.lof ℤ {t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = n}
    (fun t => BimodTensor3 R (P.X t.1.1) (P.X t.1.2.1) (P.X t.1.2.2))
    ⟨(p, q, s), h⟩ (Submodule.Quotient.mk ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c))

/-- Koszul boundary `d(a ⊗_R b) = d(a) ⊗_R b + (-1)^p a ⊗_R d(b)` on a pure tensor in
`(P ⊗_R P)_{n + 1}`. -/
def pureTensorDiff {R : Type} [Ring R] (P : BimodComplex R) :
    ∀ {p q n : ℕ}, p + q = n + 1 → P.X p → P.X q → TensorDeg P n
  | 0, 0, _, h, _, _ => False.elim (Nat.succ_ne_zero _ h.symm)
  | 0, q + 1, _, h, a, b => pureTensor P (Nat.add_right_cancel (m := 1) h) a (P.d q b)
  | p + 1, 0, _, h, a, b =>
    pureTensor P
      (Nat.add_right_cancel (n := p + 0) (m := 1) ((Nat.succ_add p 0).symm.trans h)) (P.d p a) b
  | p + 1, q + 1, _, h, a, b =>
    pureTensor P
      (Nat.add_right_cancel (n := p + (q + 1)) (m := 1)
        ((Nat.succ_add p (q + 1)).symm.trans h))
      (P.d p a) b +
      ((-1 : ℤ) ^ (p + 1)) • pureTensor P (Nat.add_right_cancel (m := 1) h) a (P.d q b)

/-- Left-counit evaluation `(ε ⊗_R id)(a ⊗_R b)` into `P_n` under the left unitor `I ⊗_R P ≅ P`. -/
def pureLeftCounit {R : Type} [Ring R] (P : BimodComplex R) (ε : P.X 0 →+ R) :
    ∀ {p q n : ℕ}, p + q = n → P.X p → P.X q → P.X n
  | 0, q, _, h, a, b =>
    bimodLeft (ε a)
      (Eq.rec (motive := fun k _ => P.X k) b ((Nat.zero_add q).symm.trans h))
  | _ + 1, _, _, _, _, _ => 0

/-- Right-counit evaluation `(id ⊗_R ε)(a ⊗_R b)` in `P_n` under the right unitor `P ⊗_R I ≅ P`. -/
def pureRightCounit {R : Type} [Ring R] (P : BimodComplex R) (ε : P.X 0 →+ R) :
    ∀ {p q n : ℕ}, p + q = n → P.X p → P.X q → P.X n
  | _, 0, _, h, a, b => bimodRight (Eq.rec (motive := fun k _ => P.X k) a h) (ε b)
  | _, _ + 1, _, _, _, _ => 0

/-- An `R`-bimodule chain morphism `ε : P → I` (where `I` is `R` in degree `0` and `0` in positive
degrees) that is a cofibrant resolution in the projective `R ⊗_ℤ Rᵒᵖ` model structure. -/
def IsCofibrantUnitResolution {R : Type} [Ring R] (P : BimodComplex R) (ε : P.X 0 →+ R) : Prop :=
  (∀ n : ℕ, Module.Projective (EnvelRing R) (P.X n)) ∧
  (∀ (r : R) (x : P.X 0), ε (bimodLeft r x) = r * ε x) ∧
  (∀ (x : P.X 0) (r : R), ε (bimodRight x r) = ε x * r) ∧
  (∀ x : P.X 1, ε (P.d 0 x) = 0) ∧
  Function.Surjective ε ∧
  (∀ x : P.X 0, ε x = 0 → ∃ y : P.X 1, P.d 0 y = x) ∧
  (∀ (n : ℕ) (x : P.X (n + 1)), P.d n x = 0 → ∃ y : P.X (n + 2), P.d (n + 1) y = x)

/-- `P` carries a comonoid structure `(Δ, counit)` in `(Ch_{≥ 0}(R-Mod-R), ⊗_R, I)` such that
`ε : P → I` is a morphism of comonoids (forcing `counit = id_I ∘ ε = ε`, and `(ε ⊗_R ε) ∘ Δ =
Δ_I ∘ ε`, which in degree `0` follows from `R ⊗_R R ≅ R` via multiplication). -/
def HasCompatibleComonoid {R : Type} [Ring R] (P : BimodComplex R) (ε : P.X 0 →+ R) : Prop :=
  ∃ (Δ : ∀ n : ℕ, P.X n →+ TensorDeg P n)
    (counit : P.X 0 →+ R)
    (tensorLeft : R → ∀ n : ℕ, TensorDeg P n →+ TensorDeg P n)
    (tensorRight : R → ∀ n : ℕ, TensorDeg P n →+ TensorDeg P n)
    (tensorDiff : ∀ n : ℕ, TensorDeg P (n + 1) →+ TensorDeg P n)
    (leftCounit : ∀ n : ℕ, TensorDeg P n →+ P.X n)
    (rightCounit : ∀ n : ℕ, TensorDeg P n →+ P.X n)
    (assocLeft : ∀ {p s n : ℕ}, p + s = n → TensorDeg P p →+ P.X s →+ Tensor3Deg P n)
    (assocRight : ∀ {p s n : ℕ}, p + s = n → P.X p →+ TensorDeg P s →+ Tensor3Deg P n)
    (deltaId : ∀ n : ℕ, TensorDeg P n →+ Tensor3Deg P n)
    (idDelta : ∀ n : ℕ, TensorDeg P n →+ Tensor3Deg P n)
    (epsMul : TensorDeg P 0 →+ R),
    (∀ (r : R) {p q n : ℕ} (h : p + q = n) (a : P.X p) (b : P.X q),
      tensorLeft r n (pureTensor P h a b) = pureTensor P h (bimodLeft r a) b) ∧
    (∀ (r : R) {p q n : ℕ} (h : p + q = n) (a : P.X p) (b : P.X q),
      tensorRight r n (pureTensor P h a b) = pureTensor P h a (bimodRight b r)) ∧
    (∀ {p q n : ℕ} (h : p + q = n + 1) (a : P.X p) (b : P.X q),
      tensorDiff n (pureTensor P h a b) = pureTensorDiff P h a b) ∧
    (∀ (n : ℕ) (r : R) (x : P.X n), Δ n (bimodLeft r x) = tensorLeft r n (Δ n x)) ∧
    (∀ (n : ℕ) (x : P.X n) (r : R), Δ n (bimodRight x r) = tensorRight r n (Δ n x)) ∧
    (∀ (n : ℕ) (x : P.X (n + 1)), Δ n (P.d n x) = tensorDiff n (Δ (n + 1) x)) ∧
    (∀ (r : R) (x : P.X 0), counit (bimodLeft r x) = r * counit x) ∧
    (∀ (x : P.X 0) (r : R), counit (bimodRight x r) = counit x * r) ∧
    (∀ x : P.X 1, counit (P.d 0 x) = 0) ∧
    (∀ {p q n : ℕ} (h : p + q = n) (a : P.X p) (b : P.X q),
      leftCounit n (pureTensor P h a b) = pureLeftCounit P counit h a b) ∧
    (∀ {p q n : ℕ} (h : p + q = n) (a : P.X p) (b : P.X q),
      rightCounit n (pureTensor P h a b) = pureRightCounit P counit h a b) ∧
    (∀ (n : ℕ) (x : P.X n), leftCounit n (Δ n x) = x) ∧
    (∀ (n : ℕ) (x : P.X n), rightCounit n (Δ n x) = x) ∧
    (∀ {p₁ p₂ p s n : ℕ} (hp : p₁ + p₂ = p) (h : p + s = n)
        (a : P.X p₁) (b : P.X p₂) (c : P.X s),
      assocLeft h (pureTensor P hp a b) c =
        pureTensor3 P (hp.symm ▸ h) a b c) ∧
    (∀ {p s₁ s₂ s n : ℕ} (hs : s₁ + s₂ = s) (h : p + s = n)
        (a : P.X p) (b : P.X s₁) (c : P.X s₂),
      assocRight h a (pureTensor P hs b c) =
        pureTensor3 P ((Nat.add_assoc p s₁ s₂).trans (hs.symm ▸ h)) a b c) ∧
    (∀ {p s n : ℕ} (h : p + s = n) (a : P.X p) (c : P.X s),
      deltaId n (pureTensor P h a c) = assocLeft h (Δ p a) c) ∧
    (∀ {p s n : ℕ} (h : p + s = n) (a : P.X p) (c : P.X s),
      idDelta n (pureTensor P h a c) = assocRight h a (Δ s c)) ∧
    (∀ (n : ℕ) (x : P.X n), deltaId n (Δ n x) = idDelta n (Δ n x)) ∧
    counit = ε ∧
    (∀ (a b : P.X 0), epsMul (pureTensor P (rfl : 0 + 0 = 0) a b) = ε a * ε b) ∧
    (∀ x : P.X 0, epsMul (Δ 0 x) = ε x)

theorem main :
    ∀ (R : Type) [Ring R],
      ∃ (P : BimodComplex R) (ε : P.X 0 →+ R),
        IsCofibrantUnitResolution P ε ∧ HasCompatibleComonoid P ε := by
  sorry

end OMA.S_mo_499408
