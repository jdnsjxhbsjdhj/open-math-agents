import Mathlib

/-!
# Foundations of `p`-adic Hodge Theory: Fontaine's `B`-Admissible Representations, Weakly Admissible Filtered `φ`-Modules, and the Characteristic-`p` Tilt/Perfection Functor

Source: https://mathoverflow.net/questions/424578
- Question: Asks for a structured roadmap to `p`-adic Hodge theory (explicitly citing Brinon–Conrad's
  CMI notes and Scholze / Fargues–Fontaine curve). We formalize three foundational pillar theorems
  from Brinon–Conrad and Scholze:

Conventions & Scope:
- Part 1 (Fontaine's Fundamental Theorem of `B`-Admissible Representations — Brinon–Conrad Ch. 5,
  Theorem 5.2.1 & Prop. 5.2.2):
  Given a field extension `E → B` (`[Field E] [Field B] [Algebra E B]`) and a group `G` acting by
  `E`-algebra automorphisms `ρB : G →* (B ≃ₐ[E] B)` with fixed field `E`
  (`∀ b : B, (∀ g : G, ρB g b = b) → ∃ c : E, algebraMap E B c = b`), and any `E`-linear
  representation `ρV : G →* (V ≃ₗ[E] V)`:
  Define the diagonal `G`-action on `B ⊗[E] V`, the Fontaine invariant module
  `D_B(V) = (B ⊗[E] V)^G ≤ B ⊗[E] V`, and the canonical `B`-linear comparison map
  `α_V : B ⊗[E] D_B(V) →ₗ[B] B ⊗[E] V`, `b ⊗ x ↦ b • x`:
  1. Unconditional injectivity: `Function.Injective (comparisonMap ρB ρV)`.
  2. Dimension bound & admissibility criterion: for finite-dimensional `V`,
     `Module.finrank E (fontaineD ρB ρV) ≤ Module.finrank E V`, with equality (`B`-admissibility)
     if and only if `Function.Bijective (comparisonMap ρB ρV)`.
  3. Subobject/quotient stability & exactness of `D_B`: for any `G`-stable subspace `W ≤ V`,
     `finrank D_B(V) ≤ finrank D_B(W) + finrank D_B(V/W)`; hence if `V` is `B`-admissible, then
     both `W` and `V/W` are `B`-admissible and `finrank D_B(V) = finrank D_B(W) + finrank D_B(V/W)`.
- Part 2 (Weakly Admissible Filtered `φ`-Modules: Exact Additivity of `t_H`, Strictness Criterion,
  and Fontaine's Automatic Strictness / Abelian Category Theorem — Brinon–Conrad §8.2):
  For finite-dimensional `K`-vector spaces with decreasing bounded filtrations (`Fil a = ⊤`,
  `Fil b = ⊥`, `a ≤ b`), define `hodgeDeg K Fil a b = ∑ i ∈ Ico a b, i * (dim Fil^i - dim Fil^{i+1})`:
  1. Summation-by-parts formula: `hodgeDeg K Fil a b = a * dim V + ∑ i ∈ Ico a b, dim Fil^{i+1}`.
  2. Exact additivity on subspace/quotient filtrations: for every subspace `W ≤ V`,
     `hodgeDeg K Fil a b = hodgeDeg K (subFil Fil W) a b + hodgeDeg K (quotFil Fil W) a b`.
  3. Coimage–image inequality & strictness equivalence: for any filtered linear map `f : V₁ →ₗ[K] V₂`,
     `hodgeDeg K (quotFil Fil₁ (ker f)) a b ≤ hodgeDeg K (subFil Fil₂ (range f)) a b`, with
     equality if and only if `f` is strict (`∀ i : ℤ, (Fil₁ i).map f = Fil₂ i ⊓ range f`).
  4. Automatic strictness & weak admissibility of kernel and image (Fontaine's theorem):
     if `D₁, D₂` are weakly admissible (with additive Newton slope/degree `t_N` satisfying
     `t_H(D) = t_N(D)` and `t_H(D') ≤ t_N(D')` on `φ`-stable subspaces), then every filtered
     `φ`-morphism `f : D₁ → D₂` is automatically strict, and both `ker f` and `range f` satisfy
     `t_H = t_N` (weak admissibility).
- Part 3 (Tilt / Perfection Functor `R^♭ = lim_{x ↦ x^p} R` in Characteristic `p` — Brinon–Conrad
  Ch. 4 / Scholze):
  For any prime `p` and commutative ring `R` of characteristic `p`:
  1. `TiltRing R p` (sequences `x : ℕ → R` with `(x (n+1))^p = x n`) forms a commutative ring of
     characteristic `p` on which the Frobenius map `x ↦ x^p` is a ring automorphism (`RingEquiv`).
  2. Universal property: for any commutative ring `S` with bijective `p`-th power map and any
     ring homomorphism `f : S →+* R`, there is a unique ring homomorphism `f̃ : S →+* TiltRing R p`
     such that `(tiltSharp R p).comp f̃ = f`.
- Not formalized: Period rings `B_HT, B_dR, B_cris, B_st`, Colmez–Fontaine's theorem ("weakly
  admissible implies admissible"), and the Fargues–Fontaine curve vector bundle classification.
-/

namespace OMA.S_mo_424578

open scoped TensorProduct

/-! ### Part 1 Definitions: Fontaine's `B`-Admissibility Formalism -/

/-- Diagonal `E`-linear action of `g ∈ G` on `B ⊗[E] V`. -/
noncomputable def diagAction {G E B V : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B)) [AddCommGroup V] [Module E V]
    (ρV : G →* (V ≃ₗ[E] V)) (g : G) :
    (B ⊗[E] V) ≃ₗ[E] (B ⊗[E] V) :=
  TensorProduct.congr (ρB g).toLinearEquiv (ρV g)

/-- Fontaine's invariant module `D_B(V) = (B ⊗[E] V)^G ≤ B ⊗[E] V`. -/
noncomputable def fontaineD {G E B V : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B)) [AddCommGroup V] [Module E V]
    (ρV : G →* (V ≃ₗ[E] V)) :
    Submodule E (B ⊗[E] V) where
  carrier := {x | ∀ g : G, diagAction ρB ρV g x = x}
  add_mem' := fun hx hy g => by rw [map_add, hx g, hy g]
  zero_mem' := fun g => map_zero (diagAction ρB ρV g)
  smul_mem' := fun c x hx g => by rw [map_smul, hx g]

/-- Fontaine's canonical `B`-linear comparison map `α_V : B ⊗[E] D_B(V) →ₗ[B] B ⊗[E] V`. -/
noncomputable def comparisonMap {G E B V : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B)) [AddCommGroup V] [Module E V]
    (ρV : G →* (V ≃ₗ[E] V)) :
    (B ⊗[E] fontaineD ρB ρV) →ₗ[B] (B ⊗[E] V) :=
  let fE : (B ⊗[E] fontaineD ρB ρV) →ₗ[E] (B ⊗[E] V) :=
    TensorProduct.lift
      { toFun := fun b =>
          { toFun := fun x => b • x.1
            map_add' := fun x y => smul_add b x.1 y.1
            map_smul' := fun c x => by
              change b • (c • x.1) = c • (b • x.1)
              rw [smul_comm] }
        map_add' := fun b₁ b₂ => by ext x; exact add_smul b₁ b₂ x.1
        map_smul' := fun c b => by
          ext x
          change (c • b) • x.1 = c • (b • x.1)
          rw [smul_assoc] }
  { toFun := fE
    map_add' := map_add fE
    map_smul' := fun b t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b' x =>
        change (b * b') • x.1 = b • (b' • x.1)
        rw [mul_smul]
      | add t₁ t₂ h₁ h₂ =>
        rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }

/-- Induced `G`-action on a `G`-stable subspace `W ≤ V`. -/
def subAction {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρV : G →* (V ≃ₗ[E] V)) (W : Submodule E V)
    (hW : ∀ (g : G) (w : V), w ∈ W → ρV g w ∈ W) :
    G →* (W ≃ₗ[E] W) where
  toFun := fun g =>
    { toFun := fun w => ⟨ρV g w.1, hW g w.1 w.2⟩
      invFun := fun w => ⟨ρV g⁻¹ w.1, hW g⁻¹ w.1 w.2⟩
      left_inv := fun w => Subtype.ext (by
        change (ρV g⁻¹) ((ρV g) w.1) = w.1
        rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl)
      right_inv := fun w => Subtype.ext (by
        change (ρV g) ((ρV g⁻¹) w.1) = w.1
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl)
      map_add' := fun x y => Subtype.ext (map_add (ρV g) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (ρV g) c x.1) }
  map_one' := by ext w; simp
  map_mul' := fun g₁ g₂ => by ext w; simp

/-- Induced `G`-action on the quotient `V ⧸ W` by a `G`-stable subspace `W ≤ V`. -/
def quotAction {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρV : G →* (V ≃ₗ[E] V)) (W : Submodule E V)
    (hW : ∀ (g : G) (w : V), w ∈ W → ρV g w ∈ W) :
    G →* ((V ⧸ W) ≃ₗ[E] (V ⧸ W)) where
  toFun := fun g =>
    { toFun := Submodule.mapQ W W (ρV g).toLinearMap (fun w hw => hW g w hw)
      invFun := Submodule.mapQ W W (ρV g⁻¹).toLinearMap (fun w hw => hW g⁻¹ w hw)
      left_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk ((ρV g⁻¹) ((ρV g) v)) = Submodule.Quotient.mk v
          rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
          rfl
      right_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk ((ρV g) ((ρV g⁻¹) v)) = Submodule.Quotient.mk v
          rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
          rfl
      map_add' := map_add _
      map_smul' := map_smul _ }
  map_one' := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | H v => simp
  map_mul' := fun g₁ g₂ => by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | H v => simp

/-! ### Part 2 Definitions: Filtered `φ`-Modules and Weak Admissibility -/

/-- Decreasing bounded filtration on a `K`-vector space `V` supported in `[a, b]`. -/
def IsBoundedFiltration (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (Fil : ℤ → Submodule K V) (a b : ℤ) : Prop :=
  a ≤ b ∧ (∀ i : ℤ, Fil (i + 1) ≤ Fil i) ∧ Fil a = ⊤ ∧ Fil b = ⊥

/-- Induced filtration `Fil^i(W) = Fil^i(V) ∩ W` on a subspace `W ≤ V`. -/
def subFil {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (Fil : ℤ → Submodule K V) (W : Submodule K V) (i : ℤ) : Submodule K W :=
  (Fil i).comap W.subtype

/-- Induced quotient filtration `Fil^i(V ⧸ W) = (Fil^i(V) + W) / W`. -/
def quotFil {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (Fil : ℤ → Submodule K V) (W : Submodule K V) (i : ℤ) : Submodule K (V ⧸ W) :=
  (Fil i).map W.mkQ

/-- Hodge degree `t_H(V, Fil) = ∑_{i ∈ [a, b)} i * (dim Fil^i - dim Fil^{i+1})`. -/
noncomputable def hodgeDeg (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (Fil : ℤ → Submodule K V) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.Ico a b,
    i * ((Module.finrank K (Fil i) : ℤ) - (Module.finrank K (Fil (i + 1)) : ℤ))

/-- Strictness of a filtered linear map `f : V₁ →ₗ[K] V₂`: `f(Fil₁^i) = Fil₂^i ∩ range f` for all `i`. -/
def IsStrictFiltered {K V₁ V₂ : Type} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (Fil₁ : ℤ → Submodule K V₁) (Fil₂ : ℤ → Submodule K V₂) (f : V₁ →ₗ[K] V₂) : Prop :=
  ∀ i : ℤ, (Fil₁ i).map f = Fil₂ i ⊓ LinearMap.range f

/-! ### Part 3 Definitions: Characteristic-`p` Tilt / Perfection Functor -/

/-- The tilt / perfection subring `R^♭ = {x : ℕ → R | ∀ n, (x (n + 1))^p = x n}` in characteristic `p`. -/
def tiltSubring (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] :
    Subring (ℕ → R) where
  carrier := {x : ℕ → R | ∀ n : ℕ, (x (n + 1)) ^ p = x n}
  mul_mem' := fun {x y} hx hy n => by
    change (x (n + 1) * y (n + 1)) ^ p = x n * y n
    rw [mul_pow, hx n, hy n]
  one_mem' := fun _ => one_pow p
  add_mem' := fun {x y} hx hy n => by
    change (x (n + 1) + y (n + 1)) ^ p = x n + y n
    rw [add_pow_char, hx n, hy n]
  zero_mem' := fun _ => zero_pow hp.out.ne_zero
  neg_mem' := fun {x} hx n => by
    change (-x (n + 1)) ^ p = -x n
    have h1 : (-x (n + 1)) ^ p + (x (n + 1)) ^ p = 0 := by
      rw [← add_pow_char, neg_add_cancel, zero_pow hp.out.ne_zero]
    rw [hx n] at h1
    exact eq_neg_of_add_eq_zero_left h1

/-- Sharp projection `♯ : R^♭ →+* R`, `x ↦ x 0`. -/
def tiltSharp (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    tiltSubring R p →+* R where
  toFun x := x.1 0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem main :
    -- Part 1: Fontaine's Fundamental Theorem of B-Admissible Representations
    (∀ (G E B V : Type) [Group G] [Field E] [Field B] [Algebra E B]
        (ρB : G →* (B ≃ₐ[E] B))
        (_hfixed : ∀ b : B, (∀ g : G, ρB g b = b) → ∃ c : E, algebraMap E B c = b)
        [AddCommGroup V] [Module E V]
        (ρV : G →* (V ≃ₗ[E] V)),
      -- 1a. Unconditional injectivity of α_V : B ⊗_E D_B(V) → B ⊗_E V
      Function.Injective (comparisonMap ρB ρV) ∧
      -- 1b. Finite-dimensional bound and bijectivity characterization of B-admissibility
      (FiniteDimensional E V →
        Module.finrank E (fontaineD ρB ρV) ≤ Module.finrank E V ∧
        (Module.finrank E (fontaineD ρB ρV) = Module.finrank E V ↔
          Function.Bijective (comparisonMap ρB ρV))) ∧
      -- 1c. Subobject/quotient stability and exactness of D_B for B-admissible representations
      (FiniteDimensional E V →
        ∀ (W : Submodule E V)
          (hW : ∀ (g : G) (w : V), w ∈ W → ρV g w ∈ W),
        Module.finrank E (fontaineD ρB ρV) ≤
          Module.finrank E (fontaineD ρB (subAction ρV W hW)) +
          Module.finrank E (fontaineD ρB (quotAction ρV W hW)) ∧
        (Module.finrank E (fontaineD ρB ρV) = Module.finrank E V →
          Module.finrank E (fontaineD ρB (subAction ρV W hW)) =
            Module.finrank E W ∧
          Module.finrank E (fontaineD ρB (quotAction ρV W hW)) =
            Module.finrank E (V ⧸ W)))) ∧
    -- Part 2: Weakly Admissible Filtered φ-Modules (Additivity, Strictness, Abelian Category)
    ((∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (Fil : ℤ → Submodule K V) (a b : ℤ),
        IsBoundedFiltration K Fil a b →
        hodgeDeg K Fil a b =
          a * (Module.finrank K V : ℤ) +
          ∑ i ∈ Finset.Ico a b, (Module.finrank K (Fil (i + 1)) : ℤ)) ∧
     (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (Fil : ℤ → Submodule K V) (a b : ℤ),
        IsBoundedFiltration K Fil a b →
        ∀ W : Submodule K V,
        hodgeDeg K Fil a b =
          hodgeDeg K (subFil Fil W) a b + hodgeDeg K (quotFil Fil W) a b) ∧
     (∀ (K V₁ V₂ : Type) [Field K] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
        [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
        (Fil₁ : ℤ → Submodule K V₁) (Fil₂ : ℤ → Submodule K V₂) (a b : ℤ)
        (f : V₁ →ₗ[K] V₂),
        IsBoundedFiltration K Fil₁ a b → IsBoundedFiltration K Fil₂ a b →
        (∀ i : ℤ, (Fil₁ i).map f ≤ Fil₂ i) →
        hodgeDeg K (quotFil Fil₁ (LinearMap.ker f)) a b ≤
          hodgeDeg K (subFil Fil₂ (LinearMap.range f)) a b ∧
        (hodgeDeg K (quotFil Fil₁ (LinearMap.ker f)) a b =
            hodgeDeg K (subFil Fil₂ (LinearMap.range f)) a b ↔
          IsStrictFiltered Fil₁ Fil₂ f)) ∧
     (∀ (K V₁ V₂ : Type) [Field K] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
        [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
        (Fil₁ : ℤ → Submodule K V₁) (Fil₂ : ℤ → Submodule K V₂) (a b : ℤ)
        (f : V₁ →ₗ[K] V₂)
        (tN₁ tN₂ tNker tNim : ℤ),
        IsBoundedFiltration K Fil₁ a b → IsBoundedFiltration K Fil₂ a b →
        (∀ i : ℤ, (Fil₁ i).map f ≤ Fil₂ i) →
        hodgeDeg K Fil₁ a b = tN₁ →
        hodgeDeg K Fil₂ a b = tN₂ →
        hodgeDeg K (subFil Fil₁ (LinearMap.ker f)) a b ≤ tNker →
        hodgeDeg K (subFil Fil₂ (LinearMap.range f)) a b ≤ tNim →
        tN₁ = tNker + tNim →
        IsStrictFiltered Fil₁ Fil₂ f ∧
        hodgeDeg K (subFil Fil₁ (LinearMap.ker f)) a b = tNker ∧
        hodgeDeg K (subFil Fil₂ (LinearMap.range f)) a b = tNim)) ∧
    -- Part 3: Characteristic-p Tilt / Perfection Functor R^♭ = lim_{x ↦ x^p} R
    (∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
      CharP (tiltSubring R p) p ∧
      (∃ φ : tiltSubring R p ≃+* tiltSubring R p, ∀ x : tiltSubring R p, φ x = x ^ p) ∧
      (∀ (S : Type) [CommRing S] [CharP S p] (f : S →+* R),
        Function.Bijective (fun s : S => s ^ p) →
        ∃! g : S →+* tiltSubring R p, (tiltSharp R p).comp g = f)) := by
  sorry

end OMA.S_mo_424578
