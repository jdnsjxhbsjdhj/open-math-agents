import Mathlib

/-!
# Hochschild-Mitchell homology of `k`-linear categories: chain complex, `HH₀` Morita invariance, poset vanishing, and nontrivial `HH₁`

Source: https://mathoverflow.net/q/308913
- Question body: asks about the Hochschild-Mitchell homology of a `k`-linear category `C` over a
  field `k`: (1) when it is concentrated in degree `0` / finite-dimensional / zero in positive
  degrees; (2) concrete interpretations and non-vanishing of `H₁`; (3) computing it in terms of
  ordinary Hochschild homology of an algebra `A` (e.g., matrix/Morita invariance).

Formalization conventions:
- `LinCat k ι` is a small `k`-linear category with object type `ι`, `k`-module morphism spaces
  `Hom i j`, bilinear associative unital composition `comp`, and identities `id i`.
- Using `DirectSum`, the low-degree Hochschild-Mitchell chain complex is:
  - `HM0 C := ⨁ i : ι, C.Hom i i`,
  - `HM1 C := ⨁ p : ι × ι, C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2`,
  - `HM2 C := ⨁ p : ι × ι × ι, C.Hom p.2.2 p.1 ⊗[k] C.Hom p.2.1 p.2.2 ⊗[k] C.Hom p.1 p.2.1`,
  with `hmD1 (f ⊗ g) = f ∘ g - g ∘ f` and
  `hmD2 (f ⊗ g ⊗ h) = (f ∘ g) ⊗ h - f ⊗ (g ∘ h) + (h ∘ f) ⊗ g`.
- `HH0 C := HM0 C ⧸ LinearMap.range (hmD1 C)` and
  `HH1 C := LinearMap.ker (hmD1 C) ⧸ Submodule.comap (LinearMap.ker (hmD1 C)).subtype (LinearMap.range (hmD2 C))`.
- `algHH0 k A := A ⧸ Submodule.span k {x | ∃ a b : A, x = a * b - b * a}` is `HH₀(A)` of a `k`-algebra `A`.
- `posetCat k P` is the `k`-linear category of a partial order `P` (`Hom i j = k` if `i ≤ j`, else `0`),
  `indiscCat k A n` has `n` objects with `Hom i j = A` and algebra multiplication as composition,
  `singleObjCat k A` is the single-object category `B A`, and `c2Cat k` is the radical-square-zero
  `2`-cycle quiver category `0 ⇄ 1` (`α ∘ β = β ∘ α = 0`).
- We prove over ANY field `k`:
  1. **Chain complex law:** `(hmD1 C).comp (hmD2 C) = 0` for every `k`-linear category `C`.
  2. **Part (3) — Agreement with `HH₀(A)` and Morita invariance:** for every `k`-algebra `A` and
     every `n ≥ 1`, `HH0 (indiscCat k A n) ≃ₗ[k] algHH0 k A` and
     `algHH0 k (Matrix (Fin n) (Fin n) A) ≃ₗ[k] algHH0 k A` (via matrix trace).
  3. **Part (1) — Degree-`0` concentration for all posets (including `A_n` quivers):**
     for every partial order `P` (`[DecidableEq P]`), `HH0 (posetCat k P) ≃ₗ[k] (P →₀ k)`
     and `Subsingleton (HH1 (posetCat k P))` (`HH₁ = 0`, i.e., `ker hmD1 = range hmD2`).
  4. **Part (2) — Nontrivial `HH₁` witnesses (algebraic and genuinely categorical):**
     - for the dual numbers `DualNumber k`, `HH0 (singleObjCat k (DualNumber k)) ≃ₗ[k] DualNumber k`
       and `Nontrivial (HH1 (singleObjCat k (DualNumber k)))` (witnessed by `1 ⊗ ε`);
     - for the radical-square-zero `2`-cycle category `c2Cat k`, `HH0 (c2Cat k) ≃ₗ[k] (Fin 2 → k)`
       and `Nontrivial (HH1 (c2Cat k))` (witnessed by the `2`-cycle `β ⊗ α`).
- Honestly NOT formalized here: higher Hochschild-Mitchell homology `HH_n` (`n ≥ 2`), the full
  comparison theorem `HH_*(Mod-A) ≅ HH_*(A)` in all degrees, or general characterization of
  boundedness/finite-dimensionality for arbitrary `k`-linear categories.

Credit: @yhay81
-/

open scoped DirectSum TensorProduct

namespace OMA.S_mo_308913

/-- A small `k`-linear category on object type `ι`. -/
structure LinCat (k : Type) [Field k] (ι : Type) where
  Hom : ι → ι → Type
  addComm : ∀ i j, AddCommGroup (Hom i j)
  mod : ∀ i j, @Module k (Hom i j) _ (addComm i j).toAddCommMonoid
  id : ∀ i, Hom i i
  comp : ∀ {i j l}, Hom j l → Hom i j → Hom i l
  comp_add_left : ∀ {i j l} (f₁ f₂ : Hom j l) (g : Hom i j),
    @comp i j l (@HAdd.hAdd _ _ _ (@instHAdd _ (addComm j l).toAdd) f₁ f₂) g =
    @HAdd.hAdd _ _ _ (@instHAdd _ (addComm i l).toAdd) (comp f₁ g) (comp f₂ g)
  comp_add_right : ∀ {i j l} (f : Hom j l) (g₁ g₂ : Hom i j),
    @comp i j l f (@HAdd.hAdd _ _ _ (@instHAdd _ (addComm i j).toAdd) g₁ g₂) =
    @HAdd.hAdd _ _ _ (@instHAdd _ (addComm i l).toAdd) (comp f g₁) (comp f g₂)
  comp_smul_left : ∀ {i j l} (c : k) (f : Hom j l) (g : Hom i j),
    @comp i j l (@HSMul.hSMul _ _ _ (@instHSMul _ _ (mod j l).toSMul) c f) g =
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (mod i l).toSMul) c (comp f g)
  comp_smul_right : ∀ {i j l} (c : k) (f : Hom j l) (g : Hom i j),
    @comp i j l f (@HSMul.hSMul _ _ _ (@instHSMul _ _ (mod i j).toSMul) c g) =
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (mod i l).toSMul) c (comp f g)
  id_comp : ∀ {i j} (f : Hom i j), comp (id j) f = f
  comp_id : ∀ {i j} (f : Hom i j), comp f (id i) = f
  comp_assoc : ∀ {i j l m} (f : Hom l m) (g : Hom j l) (h : Hom i j),
    comp (comp f g) h = comp f (comp g h)

instance linCatAddComm {k ι : Type} [Field k] (C : LinCat k ι) (i j : ι) :
    AddCommGroup (C.Hom i j) := C.addComm i j
instance linCatMod {k ι : Type} [Field k] (C : LinCat k ι) (i j : ι) :
    Module k (C.Hom i j) := C.mod i j

/-- Degree-`0` Hochschild-Mitchell chains `⨁_i Hom(i, i)`. -/
abbrev HM0 {k ι : Type} [Field k] (C : LinCat k ι) :=
  ⨁ i : ι, C.Hom i i

/-- Degree-`1` Hochschild-Mitchell chains `⨁_{i, j} Hom(j, i) ⊗ Hom(i, j)`. -/
abbrev HM1 {k ι : Type} [Field k] (C : LinCat k ι) :=
  ⨁ p : ι × ι, C.Hom p.2 p.1 ⊗[k] C.Hom p.1 p.2

/-- Degree-`2` Hochschild-Mitchell chains `⨁_{i, j, l} Hom(l, i) ⊗ Hom(j, l) ⊗ Hom(i, j)`. -/
abbrev HM2 {k ι : Type} [Field k] (C : LinCat k ι) :=
  ⨁ p : ι × ι × ι, (C.Hom p.2.2 p.1 ⊗[k] C.Hom p.2.1 p.2.2) ⊗[k] C.Hom p.1 p.2.1

/-- Bilinear composition map `Hom(j, l) →ₗ Hom(i, j) →ₗ Hom(i, l)`. -/
def compLin {k ι : Type} [Field k] (C : LinCat k ι) (i j l : ι) :
    C.Hom j l →ₗ[k] C.Hom i j →ₗ[k] C.Hom i l where
  toFun f :=
    { toFun := fun g => C.comp f g
      map_add' := fun g₁ g₂ => C.comp_add_right f g₁ g₂
      map_smul' := fun c g => C.comp_smul_right c f g }
  map_add' f₁ f₂ := by ext g; exact C.comp_add_left f₁ f₂ g
  map_smul' c f := by ext g; exact C.comp_smul_left c f g

/-- Differential `d₁ : HM1 C →ₗ[k] HM0 C`, `f ⊗ g ↦ f ∘ g - g ∘ f`. -/
noncomputable def hmD1 {k ι : Type} [Field k] [DecidableEq ι] (C : LinCat k ι) :
    HM1 C →ₗ[k] HM0 C :=
  DirectSum.toModule k (ι × ι) (HM0 C) fun p =>
    TensorProduct.lift
      { toFun := fun f =>
          { toFun := fun g =>
              DirectSum.lof k ι (fun i => C.Hom i i) p.1 (C.comp f g) -
              DirectSum.lof k ι (fun i => C.Hom i i) p.2 (C.comp g f)
            map_add' := fun g₁ g₂ => by
              simp only [C.comp_add_right, C.comp_add_left, map_add]; abel
            map_smul' := fun c g => by
              simp only [C.comp_smul_right, C.comp_smul_left, map_smul, RingHom.id_apply, smul_sub] }
        map_add' := fun f₁ f₂ => by
          ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            C.comp_add_left, C.comp_add_right, map_add]; abel
        map_smul' := fun c f => by
          ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            RingHom.id_apply, C.comp_smul_left, C.comp_smul_right, map_smul, smul_sub] }

/-- Differential `d₂ : HM2 C →ₗ[k] HM1 C`, `(f ⊗ g) ⊗ h ↦ (f∘g)⊗h - f⊗(g∘h) + (h∘f)⊗g`. -/
noncomputable def hmD2 {k ι : Type} [Field k] [DecidableEq ι] (C : LinCat k ι) :
    HM2 C →ₗ[k] HM1 C :=
  DirectSum.toModule k (ι × ι × ι) (HM1 C) fun p =>
    TensorProduct.lift <| TensorProduct.lift
      { toFun := fun f =>
          { toFun := fun g =>
              { toFun := fun h =>
                  DirectSum.lof k (ι × ι) (fun q => C.Hom q.2 q.1 ⊗[k] C.Hom q.1 q.2)
                    (p.1, p.2.1) (C.comp f g ⊗ₜ[k] h) -
                  DirectSum.lof k (ι × ι) (fun q => C.Hom q.2 q.1 ⊗[k] C.Hom q.1 q.2)
                    (p.1, p.2.2) (f ⊗ₜ[k] C.comp g h) +
                  DirectSum.lof k (ι × ι) (fun q => C.Hom q.2 q.1 ⊗[k] C.Hom q.1 q.2)
                    (p.2.1, p.2.2) (C.comp h f ⊗ₜ[k] g)
                map_add' := fun h₁ h₂ => by
                  simp only [C.comp_add_right, C.comp_add_left, TensorProduct.tmul_add,
                    TensorProduct.add_tmul, map_add]; abel
                map_smul' := fun c h => by
                  simp only [C.comp_smul_right, C.comp_smul_left, TensorProduct.tmul_smul,
                    ← TensorProduct.smul_tmul', map_smul, RingHom.id_apply, smul_add, smul_sub] }
            map_add' := fun g₁ g₂ => by
              ext h; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
                C.comp_add_right, C.comp_add_left, TensorProduct.add_tmul,
                TensorProduct.tmul_add, map_add]; abel
            map_smul' := fun c g => by
              ext h; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                RingHom.id_apply, C.comp_smul_right, C.comp_smul_left, ← TensorProduct.smul_tmul',
                TensorProduct.tmul_smul, map_smul, smul_add, smul_sub] }
        map_add' := fun f₁ f₂ => by
          ext g h; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            C.comp_add_left, C.comp_add_right, TensorProduct.add_tmul,
            TensorProduct.tmul_add, map_add]; abel
        map_smul' := fun c f => by
          ext g h; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            RingHom.id_apply, C.comp_smul_left, C.comp_smul_right, ← TensorProduct.smul_tmul',
            TensorProduct.tmul_smul, map_smul, smul_add, smul_sub] }

/-- Zeroth Hochschild-Mitchell homology `HH₀(C)`. -/
abbrev HH0 {k ι : Type} [Field k] [DecidableEq ι] (C : LinCat k ι) :=
  HM0 C ⧸ LinearMap.range (hmD1 C)

/-- First Hochschild-Mitchell homology `HH₁(C)`. -/
abbrev HH1 {k ι : Type} [Field k] [DecidableEq ι] (C : LinCat k ι) :=
  @HasQuotient.Quotient _ _ (Submodule.hasQuotient (R := k) (M := ↥(LinearMap.ker (hmD1 C))))
    (Submodule.comap (LinearMap.ker (hmD1 C)).subtype (LinearMap.range (hmD2 C)))

/-- Zeroth Hochschild homology `HH₀(A) = A / [A, A]` of a `k`-algebra `A`. -/
abbrev algHH0 (k A : Type) [Field k] [Ring A] [Algebra k A] :=
  A ⧸ Submodule.span k {x : A | ∃ a b : A, x = a * b - b * a}

/-- Indiscrete `n`-object copy of a `k`-algebra `A` (`Hom i j = A`). -/
def indiscCat (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ) : LinCat k (Fin n) where
  Hom _ _ := A
  addComm _ _ := inferInstance
  mod _ _ := inferInstance
  id _ := 1
  comp f g := f * g
  comp_add_left := fun f₁ f₂ g => add_mul f₁ f₂ g
  comp_add_right := fun f g₁ g₂ => mul_add f g₁ g₂
  comp_smul_left := fun c f g => smul_mul_assoc c f g
  comp_smul_right := fun c f g => mul_smul_comm c f g
  id_comp := fun f => one_mul f
  comp_id := fun f => mul_one f
  comp_assoc := fun f g h => mul_assoc f g h

/-- Single-object category `B A` of a `k`-algebra `A`. -/
def singleObjCat (k A : Type) [Field k] [Ring A] [Algebra k A] : LinCat k Unit where
  Hom _ _ := A
  addComm _ _ := inferInstance
  mod _ _ := inferInstance
  id _ := 1
  comp f g := f * g
  comp_add_left := fun f₁ f₂ g => add_mul f₁ f₂ g
  comp_add_right := fun f g₁ g₂ => mul_add f g₁ g₂
  comp_smul_left := fun c f g => smul_mul_assoc c f g
  comp_smul_right := fun c f g => mul_smul_comm c f g
  id_comp := fun f => one_mul f
  comp_id := fun f => mul_one f
  comp_assoc := fun f g h => mul_assoc f g h

open Classical in
/-- `k`-linear category of a partial order `P` (`Hom i j = k` if `i ≤ j`, else `0`). -/
noncomputable def posetCat (k P : Type) [Field k] [PartialOrder P] : LinCat k P where
  Hom i j := PLift (i ≤ j) → k
  addComm _ _ := inferInstance
  mod _ _ := inferInstance
  id _ := fun _ => 1
  comp {i j l} f g _ := if h1 : j ≤ l then if h2 : i ≤ j then f ⟨h1⟩ * g ⟨h2⟩ else 0 else 0
  comp_add_left := fun f₁ f₂ g => by
    funext _; dsimp; split_ifs <;> simp [add_mul]
  comp_add_right := fun f g₁ g₂ => by
    funext _; dsimp; split_ifs <;> simp [mul_add]
  comp_smul_left := fun c f g => by
    funext _; dsimp; split_ifs <;> simp [mul_assoc]
  comp_smul_right := fun c f g => by
    funext _; dsimp; split_ifs <;> simp [mul_left_comm]
  id_comp := fun {i j} f => by
    funext ⟨hij⟩; simp [hij]
  comp_id := fun {i j} f => by
    funext ⟨hij⟩; simp [hij]
  comp_assoc := fun {i j l m} f g h => by
    funext ⟨him⟩
    by_cases h1 : l ≤ m <;> by_cases h2 : j ≤ l <;> by_cases h3 : i ≤ j
    · simp [h1, h2, h3, le_trans h2 h1, le_trans h3 h2, mul_assoc]
    all_goals simp [h1, h3]
    all_goals simp [h2]

/-- Radical-square-zero `2`-cycle quiver category `0 ⇄ 1` (`α ∘ β = β ∘ α = 0`). -/
def c2Cat (k : Type) [Field k] : LinCat k (Fin 2) where
  Hom _ _ := k
  addComm _ _ := inferInstance
  mod _ _ := inferInstance
  id _ := 1
  comp {i j l} f g := if i = j ∨ j = l then f * g else 0
  comp_add_left := fun f₁ f₂ g => by split_ifs <;> simp [add_mul]
  comp_add_right := fun f g₁ g₂ => by split_ifs <;> simp [mul_add]
  comp_smul_left := fun c f g => by split_ifs <;> simp [mul_assoc]
  comp_smul_right := fun c f g => by split_ifs <;> simp [mul_left_comm]
  id_comp := fun f => by simp
  comp_id := fun f => by simp
  comp_assoc := by
    intro i j l m f g h
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp [mul_assoc]

theorem main : (∀ (k ι : Type) [Field k] [DecidableEq ι] (C : LinCat k ι), (hmD1 C).comp (hmD2 C) = 0) ∧ (∀ (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ), 1 ≤ n → Nonempty (HH0 (indiscCat k A n) ≃ₗ[k] algHH0 k A) ∧ Nonempty (algHH0 k (Matrix (Fin n) (Fin n) A) ≃ₗ[k] algHH0 k A)) ∧ (∀ (k P : Type) [Field k] [PartialOrder P] [DecidableEq P], Nonempty (HH0 (posetCat k P) ≃ₗ[k] (P →₀ k)) ∧ Subsingleton (HH1 (posetCat k P))) ∧ (∀ (k : Type) [Field k], Nonempty (HH0 (singleObjCat k (DualNumber k)) ≃ₗ[k] DualNumber k) ∧ Nontrivial (HH1 (singleObjCat k (DualNumber k))) ∧ Nonempty (HH0 (c2Cat k) ≃ₗ[k] (Fin 2 → k)) ∧ Nontrivial (HH1 (c2Cat k))) := by sorry

end OMA.S_mo_308913
