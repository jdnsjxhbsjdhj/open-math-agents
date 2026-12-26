import Mathlib

/-!
# Five-term Lyndon-Hochschild-Serre exact sequence and parabolic `Ext` in Category `O^p`

Source: https://mathoverflow.net/q/316333
- Question body: asks how to use a Lyndon-Hochschild-Serre (LHS) spectral sequence argument
  to obtain the isomorphism
  `Ext^i_{O^p}(M_I(w_I y · μ), L(w_I w · μ)) ≅ Ext^i_O(M(w_I y · μ), L(w_I w · μ))`
  for `y, w ∈ ^S W^J` and an anti-dominant integral weight `μ` (Humphreys, Category `O`, Ch. 9).

Conventions:
- For a Lie algebra `g` over a field `k`, a Lie ideal `u ◁ g`, and a `g`-module `M`, we define
  Chevalley-Eilenberg 1- and 2-cochains, cocycles (`Z1`, `Z2`), coboundaries (`B1`, `B2`),
  cohomology spaces `H1 g M` and `H2 g M`, the `u`-invariants `invU u M` as a `(g ⧸ u)`-module,
  the `g`-action on `H1 u M` (`h1Inv g u M`), and the inflation / restriction / transgression maps
  `inf1`, `res1`, `tg`, `inf2`.
- We state the full five-term Lyndon-Hochschild-Serre exact sequence:
  `0 → H^1(g/u, M^u) →[inf1] H^1(g, M) →[res1] H^1(u, M)^g →[tg] H^2(g/u, M^u) →[inf2] H^2(g, M)`,
  together with the vanishing corollary: whenever `H^1(u, M) = 0`, `inf1` is a linear isomorphism
  and `inf2` is injective.
- We also state the module-theoretic quotient-category adjunction for a two-sided ideal
  `I ⊆ A` (`Hom_A(M / I M, N) ≃+ Hom_A(M, N)` for `I`-annihilated `N`, and the `Ext^1`
  condition `I • E = 0` via the canonical map `I × (M / I M) → N`), and the concrete
  `S_3` (`sl_3`, `I = {α_1}`, `w_I = s_1`) parabolic coset dominance properties for
  `^S W^J = {e, s_2, s_2 s_1}` at `μ = -2ρ`.
- Not stated: the full higher-degree spectral sequence `E_2^{p,q} = H^p(g/u, H^q(u, M)) ⇒ H^{p+q}(g, M)`
  for arbitrary `p, q`, nor the full category `O^p` / `O` equivalence with `M_I(w_I y · μ)` for
  all semisimple Lie algebras `g` and all `i ≥ 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_316333

/-- Chevalley-Eilenberg 1-cocycles `Z¹(g, M)`. -/
def Z1 (k g M : Type) [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M] :
    Submodule k (g →ₗ[k] M) where
  carrier := {f | ∀ x y : g, f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆}
  add_mem' := fun {a b} ha hb x y => by
    show a ⁅x, y⁆ + b ⁅x, y⁆ = ⁅x, a y + b y⁆ - ⁅y, a x + b x⁆
    rw [ha x y, hb x y, lie_add, lie_add]; abel
  zero_mem' _ _ := by simp
  smul_mem' c := fun {a} ha x y => by
    show c • a ⁅x, y⁆ = ⁅x, c • a y⁆ - ⁅y, c • a x⁆
    rw [ha x y, lie_smul, lie_smul, smul_sub]

/-- Chevalley-Eilenberg 1-coboundaries `B¹(g, M) ⊆ Z¹(g, M)`. -/
def B1 (k g M : Type) [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M] :
    Submodule k (Z1 k g M) where
  carrier := {f | ∃ m : M, ∀ x : g, f.val x = ⁅x, m⁆}
  add_mem' := fun {a b} ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ => ⟨m₁ + m₂, fun x => by
    show a.val x + b.val x = ⁅x, m₁ + m₂⁆; rw [h₁ x, h₂ x, lie_add]⟩
  zero_mem' := ⟨0, fun _ => by simp⟩
  smul_mem' c := fun {a} ⟨m, hm⟩ => ⟨c • m, fun x => by
    show c • a.val x = ⁅x, c • m⁆; rw [hm x, lie_smul]⟩

/-- First Lie algebra cohomology `H¹(g, M) = Z¹(g, M) / B¹(g, M)`. -/
abbrev H1 (k g M : Type) [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M] :=
  Z1 k g M ⧸ B1 k g M

/-- Chevalley-Eilenberg 2-cocycles `Z²(g, M)`. -/
def Z2 (k g M : Type) [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M] :
    Submodule k (TensorProduct k g g →ₗ[k] M) where
  carrier := {ω | (∀ x : g, ω (TensorProduct.tmul k x x) = 0) ∧
    (∀ x y z : g,
      ⁅x, ω (TensorProduct.tmul k y z)⁆ - ⁅y, ω (TensorProduct.tmul k x z)⁆ +
      ⁅z, ω (TensorProduct.tmul k x y)⁆ - ω (TensorProduct.tmul k ⁅x, y⁆ z) +
      ω (TensorProduct.tmul k ⁅x, z⁆ y) - ω (TensorProduct.tmul k ⁅y, z⁆ x) = 0)}
  add_mem' := fun {a b} ⟨a1, a2⟩ ⟨b1, b2⟩ =>
    ⟨fun x => by simp [a1 x, b1 x],
     fun x y z => by
       have ha := a2 x y z; have hb := b2 x y z
       change ⁅x, a (TensorProduct.tmul k y z) + b (TensorProduct.tmul k y z)⁆ -
           ⁅y, a (TensorProduct.tmul k x z) + b (TensorProduct.tmul k x z)⁆ +
           ⁅z, a (TensorProduct.tmul k x y) + b (TensorProduct.tmul k x y)⁆ -
           (a (TensorProduct.tmul k ⁅x, y⁆ z) + b (TensorProduct.tmul k ⁅x, y⁆ z)) +
           (a (TensorProduct.tmul k ⁅x, z⁆ y) + b (TensorProduct.tmul k ⁅x, z⁆ y)) -
           (a (TensorProduct.tmul k ⁅y, z⁆ x) + b (TensorProduct.tmul k ⁅y, z⁆ x)) = 0
       rw [lie_add, lie_add, lie_add]
       calc _ = (⁅x, a (TensorProduct.tmul k y z)⁆ - ⁅y, a (TensorProduct.tmul k x z)⁆ +
                   ⁅z, a (TensorProduct.tmul k x y)⁆ - a (TensorProduct.tmul k ⁅x, y⁆ z) +
                   a (TensorProduct.tmul k ⁅x, z⁆ y) - a (TensorProduct.tmul k ⁅y, z⁆ x)) +
                (⁅x, b (TensorProduct.tmul k y z)⁆ - ⁅y, b (TensorProduct.tmul k x z)⁆ +
                   ⁅z, b (TensorProduct.tmul k x y)⁆ - b (TensorProduct.tmul k ⁅x, y⁆ z) +
                   b (TensorProduct.tmul k ⁅x, z⁆ y) - b (TensorProduct.tmul k ⁅y, z⁆ x)) := by abel
         _ = 0 := by rw [ha, hb, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ _ _ => by simp⟩
  smul_mem' c := fun {a} ⟨a1, a2⟩ =>
    ⟨fun x => by simp [a1 x],
     fun x y z => by
       change ⁅x, c • a (TensorProduct.tmul k y z)⁆ - ⁅y, c • a (TensorProduct.tmul k x z)⁆ +
           ⁅z, c • a (TensorProduct.tmul k x y)⁆ - c • a (TensorProduct.tmul k ⁅x, y⁆ z) +
           c • a (TensorProduct.tmul k ⁅x, z⁆ y) - c • a (TensorProduct.tmul k ⁅y, z⁆ x) = 0
       rw [lie_smul, lie_smul, lie_smul]
       calc _ = c • (⁅x, a (TensorProduct.tmul k y z)⁆ - ⁅y, a (TensorProduct.tmul k x z)⁆ +
                   ⁅z, a (TensorProduct.tmul k x y)⁆ - a (TensorProduct.tmul k ⁅x, y⁆ z) +
                   a (TensorProduct.tmul k ⁅x, z⁆ y) - a (TensorProduct.tmul k ⁅y, z⁆ x)) := by
                simp only [smul_sub, smul_add]
         _ = 0 := by rw [a2 x y z, smul_zero]⟩

/-- Chevalley-Eilenberg 2-coboundaries `B²(g, M) ⊆ Z²(g, M)`. -/
def B2 (k g M : Type) [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M] :
    Submodule k (Z2 k g M) where
  carrier := {ω | ∃ f : g →ₗ[k] M, ∀ x y : g,
    ω.val (TensorProduct.tmul k x y) = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆}
  add_mem' := fun ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ => ⟨f₁ + f₂, fun x y => by
    simp only [Submodule.coe_add, LinearMap.add_apply, h₁ x y, h₂ x y, lie_add]; abel⟩
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  smul_mem' c _ := fun ⟨f, hf⟩ => ⟨c • f, fun x y => by
    simp only [SetLike.val_smul, LinearMap.smul_apply, hf x y, lie_smul, smul_sub]⟩

/-- Second Lie algebra cohomology `H²(g, M) = Z²(g, M) / B²(g, M)`. -/
abbrev H2 (k g M : Type) [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M] :=
  Z2 k g M ⧸ B2 k g M

/-- Submodule `M^u` of `u`-invariants for a Lie ideal `u ◁ g`. -/
def invU (k g M : Type) [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (u : LieIdeal k g) : Submodule k M where
  carrier := {m | ∀ x : u, ⁅x, m⁆ = 0}
  add_mem' ha hb x := by rw [lie_add, ha x, hb x, add_zero]
  zero_mem' _ := by simp
  smul_mem' c _ ha x := by rw [lie_smul, ha x, smul_zero]

/-- `M^u` is a Lie ring module over `g ⧸ u`. -/
def invULieRingModule {k g M : Type} [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (u : LieIdeal k g) : LieRingModule (g ⧸ u) (invU k g M u) where
  bracket q m := ⟨Quotient.liftOn' q (fun x => ⁅x, m.val⁆) fun x₁ x₂ h => by
    have hsub : x₁ - x₂ ∈ u := by
      have : -x₁ + x₂ ∈ u := QuotientAddGroup.leftRel_apply.mp h
      simpa [sub_eq_add_neg, add_comm] using u.neg_mem this
    have h0 : ⁅x₁ - x₂, m.val⁆ = 0 := m.prop ⟨x₁ - x₂, hsub⟩
    rw [sub_lie] at h0; exact sub_eq_zero.mp h0,
    fun y => by
      induction q using Quotient.inductionOn' with
      | h x =>
        change ⁅y.val, ⁅x, m.val⁆⁆ = 0
        have hj : ⁅y.val, ⁅x, m.val⁆⁆ = ⁅⁅y.val, x⁆, m.val⁆ + ⁅x, ⁅y.val, m.val⁆⁆ :=
          leibniz_lie y.val x m.val
        have hmem : ⁅y.val, x⁆ ∈ u := by
          rw [← lie_skew y.val x]; exact u.neg_mem (u.lie_mem y.prop)
        have h1 : ⁅⁅y.val, x⁆, m.val⁆ = 0 := m.prop ⟨⁅y.val, x⁆, hmem⟩
        have h2 : ⁅y.val, m.val⁆ = 0 := m.prop y
        rw [hj, h1, h2, lie_zero, add_zero]⟩
  add_lie q₁ q₂ m := Subtype.ext <| by
    induction q₁ using Quotient.inductionOn' with
    | h x₁ => induction q₂ using Quotient.inductionOn' with
      | h x₂ => exact add_lie x₁ x₂ m.val
  lie_add q m₁ m₂ := Subtype.ext <| by
    induction q using Quotient.inductionOn' with
    | h x => exact lie_add x m₁.val m₂.val
  leibniz_lie q₁ q₂ m := Subtype.ext <| by
    induction q₁ using Quotient.inductionOn' with
    | h x₁ => induction q₂ using Quotient.inductionOn' with
      | h x₂ => exact leibniz_lie x₁ x₂ m.val

/-- `M^u` is a `k`-linear Lie module over `g ⧸ u`. -/
def invULieModule {k g M : Type} [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (u : LieIdeal k g) :
    @LieModule k (g ⧸ u) (invU k g M u) _ _ _ _ _ (invULieRingModule u) :=
  letI : LieRingModule (g ⧸ u) (invU k g M u) := invULieRingModule u
  { smul_lie := fun c q m => Subtype.ext <| by
      induction q using Quotient.inductionOn' with
      | h x => exact smul_lie c x m.val
    lie_smul := fun c q m => Subtype.ext <| by
      induction q using Quotient.inductionOn' with
      | h x => exact lie_smul c x m.val }

/-- `g`-invariant classes in `H¹(u, M)`: for every `x : g`, `y ↦ ⁅x, f y⁆ - f ⁅x, y⁆` is a coboundary. -/
def h1InvSub (k g M : Type) [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (u : LieIdeal k g) : Submodule k (H1 k u M) where
  carrier := {c | ∀ (f : Z1 k u M), Submodule.Quotient.mk f = c →
    ∀ x : g, ∃ m : M, ∀ y : u, ⁅x, f.val y⁆ - f.val ⟨⁅x, y.val⁆, u.lie_mem y.prop⟩ = ⁅y, m⁆}
  add_mem' {c₁ c₂} h₁ h₂ f hf x := by
    induction c₁ using Submodule.Quotient.induction_on with
    | H f₁ => induction c₂ using Submodule.Quotient.induction_on with
      | H f₂ =>
        obtain ⟨m₁, hm₁⟩ := h₁ f₁ rfl x
        obtain ⟨m₂, hm₂⟩ := h₂ f₂ rfl x
        have hsub : f - (f₁ + f₂) ∈ B1 k u M := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_add,
            Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, hf, sub_self]
        obtain ⟨m₀, hm₀⟩ := hsub
        refine ⟨m₁ + m₂ + ⁅x, m₀⁆, fun y => ?_⟩
        have hfe : ∀ z : u, f.val z = f₁.val z + f₂.val z + ⁅z, m₀⁆ := fun z => by
          have := hm₀ z; change f.val z - (f₁.val z + f₂.val z) = ⁅z, m₀⁆ at this
          exact eq_add_of_sub_eq' this
        have hact : ⁅x, ⁅y, m₀⁆⁆ - ⁅(⟨⁅x, y.val⁆, u.lie_mem y.prop⟩ : u), m₀⁆ = ⁅y, ⁅x, m₀⁆⁆ := by
          have hj : ⁅x, ⁅y.val, m₀⁆⁆ = ⁅⁅x, y.val⁆, m₀⁆ + ⁅y.val, ⁅x, m₀⁆⁆ := leibniz_lie x y.val m₀
          change ⁅x, ⁅y.val, m₀⁆⁆ - ⁅⁅x, y.val⁆, m₀⁆ = ⁅y.val, ⁅x, m₀⁆⁆
          rw [hj]; abel
        rw [hfe y, hfe _, lie_add, lie_add, lie_add, lie_add]
        calc (⁅x, f₁.val y⁆ + ⁅x, f₂.val y⁆ + ⁅x, ⁅y, m₀⁆⁆) -
                (f₁.val _ + f₂.val _ + ⁅(⟨⁅x, y.val⁆, u.lie_mem y.prop⟩ : u), m₀⁆)
            = (⁅x, f₁.val y⁆ - f₁.val _) + (⁅x, f₂.val y⁆ - f₂.val _) +
                (⁅x, ⁅y, m₀⁆⁆ - ⁅(⟨⁅x, y.val⁆, u.lie_mem y.prop⟩ : u), m₀⁆) := by abel
          _ = ⁅y, m₁⁆ + ⁅y, m₂⁆ + ⁅y, ⁅x, m₀⁆⁆ := by rw [hm₁ y, hm₂ y, hact]
  zero_mem' f hf x := by
    have hmem : f ∈ B1 k u M := (Submodule.Quotient.mk_eq_zero _).mp hf
    obtain ⟨m₀, hm₀⟩ := hmem
    refine ⟨⁅x, m₀⁆, fun y => ?_⟩
    rw [hm₀ y, hm₀ _]
    have hj : ⁅x, ⁅y.val, m₀⁆⁆ = ⁅⁅x, y.val⁆, m₀⁆ + ⁅y.val, ⁅x, m₀⁆⁆ := leibniz_lie x y.val m₀
    change ⁅x, ⁅y.val, m₀⁆⁆ - ⁅⁅x, y.val⁆, m₀⁆ = ⁅y.val, ⁅x, m₀⁆⁆
    rw [hj]; abel
  smul_mem' c {c₁} h₁ f hf x := by
    induction c₁ using Submodule.Quotient.induction_on with
    | H f₁ =>
      obtain ⟨m₁, hm₁⟩ := h₁ f₁ rfl x
      have hsub : f - c • f₁ ∈ B1 k u M := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul,
          Submodule.mkQ_apply, Submodule.mkQ_apply, hf, sub_self]
      obtain ⟨m₀, hm₀⟩ := hsub
      refine ⟨c • m₁ + ⁅x, m₀⁆, fun y => ?_⟩
      have hfe : ∀ z : u, f.val z = c • f₁.val z + ⁅z, m₀⁆ := fun z => by
        have := hm₀ z; change f.val z - c • f₁.val z = ⁅z, m₀⁆ at this
        exact eq_add_of_sub_eq' this
      have hact : ⁅x, ⁅y, m₀⁆⁆ - ⁅(⟨⁅x, y.val⁆, u.lie_mem y.prop⟩ : u), m₀⁆ = ⁅y, ⁅x, m₀⁆⁆ := by
        have hj : ⁅x, ⁅y.val, m₀⁆⁆ = ⁅⁅x, y.val⁆, m₀⁆ + ⁅y.val, ⁅x, m₀⁆⁆ := leibniz_lie x y.val m₀
        change ⁅x, ⁅y.val, m₀⁆⁆ - ⁅⁅x, y.val⁆, m₀⁆ = ⁅y.val, ⁅x, m₀⁆⁆
        rw [hj]; abel
      rw [hfe y, hfe _, lie_add, lie_smul]
      calc (c • ⁅x, f₁.val y⁆ + ⁅x, ⁅y, m₀⁆⁆) - (c • f₁.val _ + ⁅(⟨⁅x, y.val⁆, u.lie_mem y.prop⟩ : u), m₀⁆)
          = c • (⁅x, f₁.val y⁆ - f₁.val _) + (⁅x, ⁅y, m₀⁆⁆ - ⁅(⟨⁅x, y.val⁆, u.lie_mem y.prop⟩ : u), m₀⁆) := by
              rw [smul_sub]; abel
        _ = c • ⁅y, m₁⁆ + ⁅y, ⁅x, m₀⁆⁆ := by rw [hm₁ y, hact]
        _ = ⁅y, c • m₁ + ⁅x, m₀⁆⁆ := by
              rw [show c • ⁅y, m₁⁆ = ⁅y.val, c • m₁⁆ from (lie_smul c y.val m₁).symm]
              exact (lie_add y.val (c • m₁) ⁅x, m₀⁆).symm

/-- Restriction `res₁ : H¹(g, M) →ₗ[k] H¹(u, M)`. -/
def res1 {k g M : Type} [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (u : LieIdeal k g) : H1 k g M →ₗ[k] H1 k u M :=
  (B1 k g M).liftQ
    { toFun := fun f => Submodule.Quotient.mk
        ⟨f.val.comp u.toSubmodule.subtype, fun x y => f.prop x.val y.val⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun f ⟨m, hm⟩ => by
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨m, fun y => hm y.val⟩

/-- Exact five-term Lyndon-Hochschild-Serre sequence for `(g, u, M)`, its vanishing corollary
when `H¹(u, M) = 0`, the quotient-category `Hom`/`Ext¹` adjunction for a two-sided ideal, and
the `S_3` (`sl_3`, `I = {α₁}`) parabolic coset dominance properties at `μ = -2ρ`. -/
theorem main : (∀ (k g M : Type) [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M] (u : LieIdeal k g), letI : LieRingModule (g ⧸ u) (invU k g M u) := invULieRingModule u; letI : LieModule k (g ⧸ u) (invU k g M u) := invULieModule u; ∃ (inf1 : H1 k (g ⧸ u) (invU k g M u) →ₗ[k] H1 k g M) (inf2 : H2 k (g ⧸ u) (invU k g M u) →ₗ[k] H2 k g M) (tg : h1InvSub k g M u →ₗ[k] H2 k (g ⧸ u) (invU k g M u)), Function.Injective inf1 ∧ (∀ c : H1 k g M, res1 u c ∈ h1InvSub k g M u) ∧ (∀ c : H1 k g M, res1 u c = 0 ↔ c ∈ LinearMap.range inf1) ∧ (∀ (c : h1InvSub k g M u), tg c = 0 ↔ ∃ c' : H1 k g M, res1 u c' = c.val) ∧ (∀ c : H2 k (g ⧸ u) (invU k g M u), inf2 c = 0 ↔ c ∈ LinearMap.range tg) ∧ (Subsingleton (H1 k u M) → Function.Bijective inf1 ∧ Function.Injective inf2)) ∧ (∀ (A : Type) [Ring A] (I : TwoSidedIdeal A) (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N], (∀ a ∈ I, ∀ n : N, a • n = 0) → let IM : Submodule A M := Submodule.span A {x : M | ∃ a ∈ I, ∃ m₀ : M, x = a • m₀}; Nonempty (((M ⧸ IM) →ₗ[A] N) ≃+ (M →ₗ[A] N)) ∧ (∀ (E : Type) [AddCommGroup E] [Module A E] (ι : N →ₗ[A] E) (π : E →ₗ[A] M ⧸ IM), Function.Injective ι → Function.Surjective π → LinearMap.range ι = LinearMap.ker π → ∃ φ : I → (M ⧸ IM) →+ N, (∀ (a : I) (e : E), ι (φ a (π e)) = a.val • e) ∧ (∀ (r : A) (a : I) (m : M ⧸ IM), φ ⟨r * a.val, I.mul_mem_left r a.val a.prop⟩ m = r • φ a m) ∧ ((∀ a ∈ I, ∀ e : E, a • e = 0) ↔ ∀ a : I, φ a = 0))) ∧ (∀ (μ : Fin 3 → ℤ), μ 0 < μ 1 → μ 1 < μ 2 → let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2; let act : Equiv.Perm (Fin 3) → (Fin 3 → ℤ) := fun w i => μ (w⁻¹ i); let SWJ : Finset (Equiv.Perm (Fin 3)) := {1, s2, s2 * s1}; (∀ y ∈ SWJ, act y 0 < act y 1 ∧ act (s1 * y) 1 < act (s1 * y) 0) ∧ (∀ y ∈ SWJ, ∀ w ∈ SWJ, act y ≠ act (s1 * w)) ∧ (∀ w : Equiv.Perm (Fin 3), w ∈ SWJ ∨ s1 * w ∈ SWJ)) := by sorry

end OMA.S_mo_316333
