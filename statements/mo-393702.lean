import Mathlib

/-!
# Restriction to a compact part and representatives of the class mu

Source: https://mathoverflow.net/questions/393702
Credit: @Kay0k1

The post computes a Seiberg-Witten invariant of `X` with a geometric representative `D_K` of the class
`μ^(d/2)` which lives on the configurations over a compact part `K` of `X`.  Question Q1 is whether this is sound.  The
argument of the post has two formal steps: the bundle over the irreducible configurations of `X` is the pullback of the
bundle for `K`, and the invariant is the number `#(D_K ∩ r(M))`, where `M` is the moduli space.  The theorem
proves the first step and determines when the second one is correct.

A `Gauge` consists of a gauge group `G`, a space `C` of configurations, the evaluation `ev` of gauge transformations at the
base point and the constant gauge transformations `cst`.  `Bt = C / ker ev` is the based quotient, `B = C / G` is the
quotient, and the circle acts on `Bt` by `rot`.  A `Restr` is a restriction to `K`, where the base point lies in `K`.
For `X` the space `C` consists of the configurations with irreducible restriction to `K`, so that `B` is the
domain `dom(r)` of the post.

(1) `Bt(X)` is the pullback of `Bt(K)` along `r`, as a topological space with an action of the circle.
(2) An equivariant map from `Bt(K)` to `ℂ^m` is a section of the sum of `m` copies of the line bundle.  Its zeros `D_K` form
    a representative of `μ^m`.  The pulled back section is a section over `dom(r)`, and its zeros are `r⁻¹(D_K)`.
(3) Let `Sol` be the set of monopoles and assume unique continuation: monopoles with the same restriction to `K` are equal.
    Then `r` is injective on the moduli space if and only if each gauge transformation over `K` which relates the
    restrictions of two monopoles extends to `X`.
(4) If `r` is injective on `M`, then the count of `M ∩ r⁻¹(D_K)` with signs is the count of `r(M) ∩ D_K` with signs.
(5) If `r` is not injective this may fail.  All assumptions, with unique continuation, hold in an example where `M` has two
    points and `r(M)` has one point.  So in general one has to use `r⁻¹(D_K)`, or count with multiplicities.
(6) Extension is automatic for continuous gauge transformations if `K` is closed, simply connected and locally path connected,
    for instance if `K` is a ball.
-/

namespace OMA.S_mo_393702

/-- Gauge group and configurations. -/
structure Gauge : Type 1 where
  G : Type
  C : Type
  grp : Group G
  topG : TopologicalSpace G
  topC : TopologicalSpace C
  act : MulAction G C
  cont : ContinuousSMul G C
  ev : G →* Circle
  cst : Circle →* G
  cst_cont : Continuous cst
  ev_cst : ∀ z, ev (cst z) = z
  cst_comm : ∀ z g, cst z * g = g * cst z

instance (A : Gauge) : Group A.G := A.grp
instance (A : Gauge) : TopologicalSpace A.G := A.topG
instance (A : Gauge) : TopologicalSpace A.C := A.topC
instance (A : Gauge) : MulAction A.G A.C := A.act
instance (A : Gauge) : ContinuousSMul A.G A.C := A.cont

/-- Equivalence under the based gauge group. -/
def Gauge.based (A : Gauge) : Setoid A.C where
  r x y := ∃ g : A.G, A.ev g = 1 ∧ g • x = y
  iseqv := ⟨fun x => ⟨1, map_one _, one_smul _ x⟩,
    fun {x y} ⟨g, h, e⟩ => ⟨g⁻¹, by rw [map_inv, h, inv_one], by rw [← e, inv_smul_smul]⟩,
    fun {x y z} ⟨g, h, e⟩ ⟨g', h', e'⟩ => ⟨g' * g, by rw [map_mul, h, h', one_mul], by rw [mul_smul, e, e']⟩⟩

/-- Equivalence under the gauge group. -/
def Gauge.full (A : Gauge) : Setoid A.C where
  r x y := ∃ g : A.G, g • x = y
  iseqv := ⟨fun x => ⟨1, one_smul _ x⟩, fun {x y} ⟨g, e⟩ => ⟨g⁻¹, by rw [← e, inv_smul_smul]⟩,
    fun {x y z} ⟨g, e⟩ ⟨g', e'⟩ => ⟨g' * g, by rw [mul_smul, e, e']⟩⟩

/-- The based quotient, the total space of the universal circle bundle. -/
def Gauge.Bt (A : Gauge) : Type := Quotient A.based

/-- The quotient by the gauge group. -/
def Gauge.B (A : Gauge) : Type := Quotient A.full

instance (A : Gauge) : TopologicalSpace A.Bt := inferInstanceAs (TopologicalSpace (Quotient A.based))
instance (A : Gauge) : TopologicalSpace A.B := inferInstanceAs (TopologicalSpace (Quotient A.full))

/-- The class of a configuration in the based quotient. -/
def Gauge.mkBt (A : Gauge) (x : A.C) : A.Bt := Quotient.mk A.based x

/-- The class of a configuration in the quotient. -/
def Gauge.mkB (A : Gauge) (x : A.C) : A.B := Quotient.mk A.full x

/-- The projection of the circle bundle. -/
def Gauge.proj (A : Gauge) : A.Bt → A.B :=
  Quotient.lift A.mkB fun _ _ ⟨g, _, e⟩ => Quotient.sound (s := A.full) ⟨g, e⟩

/-- The action of the circle by constant gauge transformations. -/
noncomputable def Gauge.rot (A : Gauge) (z : Circle) : A.Bt → A.Bt :=
  Quotient.lift (fun x => A.mkBt (A.cst z • x)) fun _ _ ⟨g, h, e⟩ =>
    Quotient.sound (s := A.based) ⟨g, h, by rw [← e, ← mul_smul, ← mul_smul, A.cst_comm]⟩

/-- All configurations are irreducible: the gauge group acts freely. -/
def Gauge.Free (A : Gauge) : Prop := ∀ (g : A.G) (x : A.C), g • x = x → g = 1

/-- Restriction to a part which contains the base point. -/
structure Restr (X K : Gauge) where
  ρ : X.G →* K.G
  res : X.C → K.C
  cont : Continuous res
  equiv : ∀ g x, res (g • x) = ρ g • res x
  ev_ρ : ∀ g, K.ev (ρ g) = X.ev g
  ρ_cst : ∀ z, ρ (X.cst z) = K.cst z

/-- The restriction map on the based quotients. -/
def Restr.rBt {X K : Gauge} (R : Restr X K) : X.Bt → K.Bt :=
  Quotient.lift (fun x => K.mkBt (R.res x)) fun _ _ ⟨g, h, e⟩ =>
    Quotient.sound (s := K.based) ⟨R.ρ g, by rw [R.ev_ρ, h], by rw [← e, R.equiv]⟩

/-- The restriction map `r` on the quotients. -/
def Restr.r {X K : Gauge} (R : Restr X K) : X.B → K.B :=
  Quotient.lift (fun x => K.mkB (R.res x)) fun _ _ ⟨g, e⟩ =>
    Quotient.sound (s := K.full) ⟨R.ρ g, by rw [← e, R.equiv]⟩

/-- A continuous section of the sum of `m` copies of the line bundle, as an equivariant map. -/
def IsSection (A : Gauge) {m : ℕ} (s : A.Bt → Fin m → ℂ) : Prop :=
  Continuous s ∧ ∀ z e, s (A.rot z e) = (z : ℂ) • s e

/-- The zeros of a section in the base. -/
def zeros (A : Gauge) {m : ℕ} (s : A.Bt → Fin m → ℂ) : Set A.B := {b | ∃ e, A.proj e = b ∧ s e = 0}

theorem main :
    (∀ (X K : Gauge) (R : Restr X K), K.Free → T2Space K.Bt →
      -- (1)
      (∃ Φ : X.Bt ≃ₜ {p : X.B × K.Bt // R.r p.1 = K.proj p.2}, ∀ e, (Φ e).1 = (X.proj e, R.rBt e)) ∧
      (∀ z e, R.rBt (X.rot z e) = K.rot z (R.rBt e)) ∧
      -- (2)
      (∀ (m : ℕ) (s : K.Bt → Fin m → ℂ), IsSection K s →
        IsSection X (s ∘ R.rBt) ∧ zeros X (s ∘ R.rBt) = R.r ⁻¹' zeros K s) ∧
      -- (3)
      (∀ Sol : Set X.C, (∀ g : X.G, ∀ x ∈ Sol, g • x ∈ Sol) → Set.InjOn R.res Sol →
        (Set.InjOn R.r (X.mkB '' Sol) ↔
          ∀ x ∈ Sol, ∀ y ∈ Sol, ∀ u : K.G, u • R.res x = R.res y → ∃ g, R.ρ g = u)) ∧
      -- (4)
      (∀ (M : Set X.B) (D : Set K.B) (sgn : X.B → ℤ) (sgn' : K.B → ℤ), Set.InjOn R.r M →
        (∀ b ∈ M, sgn' (R.r b) = sgn b) →
          ∑ᶠ b ∈ M ∩ R.r ⁻¹' D, sgn b = ∑ᶠ y ∈ R.r '' M ∩ D, sgn' y)) ∧
    -- (5)
    (∃ (X K : Gauge) (R : Restr X K) (Sol : Set X.C), K.Free ∧ T2Space K.Bt ∧ (∀ g : X.G, ∀ x ∈ Sol, g • x ∈ Sol) ∧
      Set.InjOn R.res Sol ∧ (X.mkB '' Sol).ncard = 2 ∧ (R.r '' (X.mkB '' Sol)).ncard = 1) ∧
    -- (6)
    (∀ (X : Type) [TopologicalSpace X] [NormalSpace X] (K : Set X), IsClosed K → SimplyConnectedSpace K →
      LocallyPathConnectedSpace K → ∀ u : C(K, Circle), ∃ v : C(X, Circle), v.restrict K = u) := by
  sorry

end OMA.S_mo_393702
