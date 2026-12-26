import Mathlib

/-!
# Refutation and Local-Coefficient Analysis of the Proposed Leray–Hirsch Variant (MO 248686)

Source: https://mathoverflow.net/questions/248686

MathOverflow 248686 proposes a variant of the Leray–Hirsch theorem over a field `k`:
for a fibration `F ↪ E → B`, assume `H_*(E; k) → H_*(B; k)` is surjective, deduce `d^r_{*,0} = 0`
from the edge homomorphism, and conclude via the coalgebra structure on `E^r` that the Serre
spectral sequence degenerates at `E^2`.

This formalization resolves the question in three parts:
1. **Algebraic refutation of the coalgebra coderivation claim**: Over every field `k`, the
   6-dimensional bigraded `k`-coalgebra `PageE2 k` (modeling `H_*(S^2; k) ⊗ H_{≤ 2}(ΩS^2; k)`)
   satisfies coassociativity, left/right counit, and cocommutativity, yet admits a nonzero
   bidegree-`(-2, 1)` differential `diffE2 k` (`d² = 0`, `d ≠ 0`, `ε ∘ d = 0`) that vanishes
   identically on both the base row `q = 0` and the fiber column `p = 0` while satisfying both
   the ungraded and Koszul-signed coalgebra coderivation laws.
2. **Topological/group-cohomological refutation via `BC_8 → BM_{16} → BC_2` over `𝔽_2`**:
   For the split extension `1 → C_8 → M_{16} → C_2 → 1` (`M_{16} = C_8 ⋊_5 C_2`), the projection
   `π : M_{16} → C_2` splits (so `π^* : H^n(C_2, 𝔽_2) → H^n(M_{16}, 𝔽_2)` is injective and
   dually `π_* : H_n(M_{16}, 𝔽_2) → H_n(C_2, 𝔽_2)` is surjective for all `n ≤ 2`), and the
   Lyndon–Hochschild–Serre `E_2`-page in total degree 2 has dimensions `1 + 1 + 1 = 3`, yet
   `dim_{𝔽_2} H^2(M_{16}, 𝔽_2) = 2 < 3` and the fiber edge map `H^2(M_{16}, 𝔽_2) → H^2(C_8, 𝔽_2)`
   is identically zero despite `dim_{𝔽_2} H^0(C_2, H^2(C_8, 𝔽_2)) = 1`.
3. **Nontrivial local-coefficient contrast via `BV_4 → BD_8 → BC_2` over `𝔽_2`**:
   For the split extension `1 → V_4 → D_8 → C_2 → 1` (`D_8 = V_4 ⋊_{swap} C_2`), the induced
   local coefficient system `C_2 ↷ H^1(V_4, 𝔽_2)` is genuinely nontrivial, `π` splits (so `π^*`
   is injective for all `n ≤ 2`), the `E_2`-page dimensions in degree 2 (`1 + 0 + 2 = 3`) match
   `dim_{𝔽_2} H^2(D_8, 𝔽_2) = 3`, and the fiber edge map `H^2(D_8, 𝔽_2) → H^2(V_4, 𝔽_2)`
   surjects onto the `C_2`-invariants `H^0(C_2, H^2(V_4, 𝔽_2))`.
-/

namespace OMA.S_mo_248686

open scoped TensorProduct

/-! ### Part 1: Bigraded Coalgebra and Coderivation -/

/-- Basis index `(i, j)` represents a generator in bidegree `(2*i, j)` of `H_*(S^2) ⊗ H_{≤2}(ΩS^2)`. -/
abbrev PageE2 (k : Type*) := (Fin 2 × Fin 3) → k

def bidegP (a : Fin 2 × Fin 3) : ℕ := 2 * a.1.val

def bidegQ (a : Fin 2 × Fin 3) : ℕ := a.2.val

def basisVec (k : Type*) [CommRing k] (a : Fin 2 × Fin 3) : PageE2 k :=
  Pi.single a 1

def comulBasis (k : Type*) [CommRing k] :
    Fin 2 × Fin 3 → TensorProduct k (PageE2 k) (PageE2 k)
  | (0, 0) => basisVec k (0, 0) ⊗ₜ[k] basisVec k (0, 0)
  | (1, 0) => basisVec k (1, 0) ⊗ₜ[k] basisVec k (0, 0) +
              basisVec k (0, 0) ⊗ₜ[k] basisVec k (1, 0)
  | (0, 1) => basisVec k (0, 1) ⊗ₜ[k] basisVec k (0, 0) +
              basisVec k (0, 0) ⊗ₜ[k] basisVec k (0, 1)
  | (0, 2) => basisVec k (0, 2) ⊗ₜ[k] basisVec k (0, 0) +
              basisVec k (0, 0) ⊗ₜ[k] basisVec k (0, 2)
  | (1, 1) => basisVec k (1, 1) ⊗ₜ[k] basisVec k (0, 0) +
              basisVec k (1, 0) ⊗ₜ[k] basisVec k (0, 1) +
              basisVec k (0, 1) ⊗ₜ[k] basisVec k (1, 0) +
              basisVec k (0, 0) ⊗ₜ[k] basisVec k (1, 1)
  | (1, 2) => basisVec k (1, 2) ⊗ₜ[k] basisVec k (0, 0) +
              basisVec k (1, 0) ⊗ₜ[k] basisVec k (0, 2) +
              basisVec k (0, 2) ⊗ₜ[k] basisVec k (1, 0) +
              basisVec k (0, 0) ⊗ₜ[k] basisVec k (1, 2)

def comul (k : Type*) [CommRing k] :
    PageE2 k →ₗ[k] TensorProduct k (PageE2 k) (PageE2 k) where
  toFun v := ∑ a : Fin 2 × Fin 3, v a • comulBasis k a
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

def counit (k : Type*) [CommRing k] : PageE2 k →ₗ[k] k where
  toFun v := v (0, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def koszulSign (k : Type*) [CommRing k] : PageE2 k →ₗ[k] PageE2 k where
  toFun v a := (-1 : k) ^ (bidegP a + bidegQ a) * v a
  map_add' u v := by
    funext a
    simp only [Pi.add_apply, mul_add]
  map_smul' c v := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm]

def baseRow (k : Type*) [CommRing k] : Submodule k (PageE2 k) where
  carrier := { v | ∀ a : Fin 2 × Fin 3, a.2 ≠ 0 → v a = 0 }
  zero_mem' _ _ := rfl
  add_mem' hu hv a ha := by
    simp only [Pi.add_apply, hu a ha, hv a ha, add_zero]
  smul_mem' c _ hv a ha := by
    simp only [Pi.smul_apply, smul_eq_mul, hv a ha, mul_zero]

def fiberCol (k : Type*) [CommRing k] : Submodule k (PageE2 k) where
  carrier := { v | ∀ a : Fin 2 × Fin 3, a.1 ≠ 0 → v a = 0 }
  zero_mem' _ _ := rfl
  add_mem' hu hv a ha := by
    simp only [Pi.add_apply, hu a ha, hv a ha, add_zero]
  smul_mem' c _ hv a ha := by
    simp only [Pi.smul_apply, smul_eq_mul, hv a ha, mul_zero]

def diffE2 (k : Type*) [CommRing k] : PageE2 k →ₗ[k] PageE2 k where
  toFun v := v (1, 1) • basisVec k (0, 2)
  map_add' u v := by
    simp only [Pi.add_apply, add_smul]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]

/-! ### Part 2: Inhomogeneous Group Cohomology in Degrees 0, 1, 2 -/

def H0 {G k M : Type*} [Group G] [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : G →* Module.End k M) : Submodule k M where
  carrier := { m | ∀ g : G, ρ g m = m }
  zero_mem' g := map_zero (ρ g)
  add_mem' hu hv g := by rw [map_add, hu g, hv g]
  smul_mem' c _ hv g := by rw [map_smul, hv g]

def Z1 {G k M : Type*} [Group G] [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : G →* Module.End k M) : Submodule k (G → M) where
  carrier := { f | ∀ g h : G, f (g * h) = ρ g (f h) + f g }
  zero_mem' g h := by simp only [Pi.zero_apply, map_zero, add_zero]
  add_mem' hu hv g h := by
    simp only [Pi.add_apply, map_add, hu g h, hv g h]
    rw [add_add_add_comm]
  smul_mem' c _ hv g h := by
    simp only [Pi.smul_apply, map_smul, hv g h, smul_add]

def d0 {G k M : Type*} [Group G] [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : G →* Module.End k M) : M →ₗ[k] Z1 ρ where
  toFun m := ⟨fun g => ρ g m - m, fun g h => by
    change ρ (g * h) m - m = ρ g (ρ h m - m) + (ρ g m - m)
    rw [map_mul, Module.End.mul_apply, map_sub, sub_add_sub_cancel]⟩
  map_add' x y := by
    apply Subtype.ext
    funext g
    change ρ g (x + y) - (x + y) = (ρ g x - x) + (ρ g y - y)
    rw [map_add, add_sub_add_comm]
  map_smul' c x := by
    apply Subtype.ext
    funext g
    change ρ g (c • x) - c • x = c • (ρ g x - x)
    rw [map_smul, smul_sub]

abbrev H1 {G k M : Type*} [Group G] [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : G →* Module.End k M) :=
  Z1 ρ ⧸ LinearMap.range (d0 ρ)

def Z2 {G k M : Type*} [Group G] [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : G →* Module.End k M) : Submodule k (G × G → M) where
  carrier := { f | ∀ g h l : G,
    ρ g (f (h, l)) - f (g * h, l) + f (g, h * l) - f (g, h) = 0 }
  zero_mem' g h l := by simp only [Pi.zero_apply, map_zero, sub_self, add_zero]
  add_mem' {u v} hu hv g h l := by
    simp only [Pi.add_apply, map_add]
    have h1 := hu g h l
    have h2 := hv g h l
    calc
      (ρ g (u (h, l)) + ρ g (v (h, l))) - (u (g * h, l) + v (g * h, l)) +
          (u (g, h * l) + v (g, h * l)) - (u (g, h) + v (g, h))
          = (ρ g (u (h, l)) - u (g * h, l) + u (g, h * l) - u (g, h)) +
            (ρ g (v (h, l)) - v (g * h, l) + v (g, h * l) - v (g, h)) := by abel
      _ = 0 + 0 := by rw [h1, h2]
      _ = 0 := add_zero 0
  smul_mem' c v hv g h l := by
    simp only [Pi.smul_apply, map_smul]
    rw [← smul_sub, ← smul_add, ← smul_sub, hv g h l, smul_zero]

def d1 {G k M : Type*} [Group G] [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : G →* Module.End k M) : (G → M) →ₗ[k] Z2 ρ where
  toFun α := ⟨fun p => ρ p.1 (α p.2) - α (p.1 * p.2) + α p.1, fun g h l => by
    change ρ g (ρ h (α l) - α (h * l) + α h) -
      (ρ (g * h) (α l) - α (g * h * l) + α (g * h)) +
      (ρ g (α (h * l)) - α (g * (h * l)) + α g) -
      (ρ g (α h) - α (g * h) + α g) = 0
    rw [map_add, map_sub, map_mul, Module.End.mul_apply, mul_assoc]
    abel⟩
  map_add' α β := by
    apply Subtype.ext
    funext p
    change ρ p.1 (α p.2 + β p.2) - (α (p.1 * p.2) + β (p.1 * p.2)) + (α p.1 + β p.1) =
      (ρ p.1 (α p.2) - α (p.1 * p.2) + α p.1) + (ρ p.1 (β p.2) - β (p.1 * p.2) + β p.1)
    rw [map_add, add_sub_add_comm, add_add_add_comm]
  map_smul' c α := by
    apply Subtype.ext
    funext p
    change ρ p.1 (c • α p.2) - c • α (p.1 * p.2) + c • α p.1 =
      c • (ρ p.1 (α p.2) - α (p.1 * p.2) + α p.1)
    rw [map_smul, ← smul_sub, ← smul_add]

abbrev H2 {G k M : Type*} [Group G] [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : G →* Module.End k M) :=
  Z2 ρ ⧸ LinearMap.range (d1 ρ)

def trivAct (G k : Type*) [Group G] [CommRing k] : G →* Module.End k k where
  toFun _ := LinearMap.id
  map_one' := rfl
  map_mul' _ _ := rfl

def pullbackH0 {G H : Type*} [Group G] [Group H] (_φ : G →* H) (k : Type*) [CommRing k] :
    H0 (trivAct H k) →ₗ[k] H0 (trivAct G k) where
  toFun x := ⟨x.1, fun _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullbackZ1 {G H : Type*} [Group G] [Group H] (φ : G →* H) (k : Type*) [CommRing k] :
    Z1 (trivAct H k) →ₗ[k] Z1 (trivAct G k) where
  toFun f := ⟨fun g => f.1 (φ g), fun g₁ g₂ => by
    change f.1 (φ (g₁ * g₂)) = f.1 (φ g₂) + f.1 (φ g₁)
    rw [map_mul]
    exact f.2 (φ g₁) (φ g₂)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullbackH1 {G H : Type*} [Group G] [Group H] (φ : G →* H) (k : Type*) [CommRing k] :
    H1 (trivAct H k) →ₗ[k] H1 (trivAct G k) :=
  Submodule.mapQ (LinearMap.range (d0 (trivAct H k))) (LinearMap.range (d0 (trivAct G k)))
    (pullbackZ1 φ k) (by
      rintro _ ⟨m, rfl⟩
      exact ⟨m, by
        apply Subtype.ext
        funext g
        rfl⟩)

def pullbackZ2 {G H : Type*} [Group G] [Group H] (φ : G →* H) (k : Type*) [CommRing k] :
    Z2 (trivAct H k) →ₗ[k] Z2 (trivAct G k) where
  toFun f := ⟨fun p => f.1 (φ p.1, φ p.2), fun g h l => by
    change f.1 (φ h, φ l) - f.1 (φ (g * h), φ l) + f.1 (φ g, φ (h * l)) - f.1 (φ g, φ h) = 0
    rw [map_mul, map_mul]
    exact f.2 (φ g) (φ h) (φ l)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullbackH2 {G H : Type*} [Group G] [Group H] (φ : G →* H) (k : Type*) [CommRing k] :
    H2 (trivAct H k) →ₗ[k] H2 (trivAct G k) :=
  Submodule.mapQ (LinearMap.range (d1 (trivAct H k))) (LinearMap.range (d1 (trivAct G k)))
    (pullbackZ2 φ k) (by
      rintro _ ⟨α, rfl⟩
      exact ⟨fun g => α (φ g), by
        apply Subtype.ext
        funext p
        change α (φ p.2) - α (φ (p.1 * p.2)) + α (φ p.1) =
          α (φ p.2) - α (φ p.1 * φ p.2) + α (φ p.1)
        rw [map_mul]⟩)

/-- Induced left `Q`-action on `H^0(N, k)` for a group action `ψ : Q →* MulAut N`. -/
def actH0 {N Q : Type*} [Group N] [Group Q] (ψ : Q →* MulAut N) (k : Type*) [CommRing k] :
    Q →* Module.End k (H0 (trivAct N k)) where
  toFun q := pullbackH0 ((ψ q)⁻¹ : MulAut N).toMonoidHom k
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Induced left `Q`-action on `H^1(N, k)` for a group action `ψ : Q →* MulAut N`. -/
def actH1 {N Q : Type*} [Group N] [Group Q] (ψ : Q →* MulAut N) (k : Type*) [CommRing k] :
    Q →* Module.End k (H1 (trivAct N k)) where
  toFun q := pullbackH1 ((ψ q)⁻¹ : MulAut N).toMonoidHom k
  map_one' := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro f
    change Submodule.Quotient.mk (pullbackZ1 ((ψ 1)⁻¹ : MulAut N).toMonoidHom k f) =
      Submodule.Quotient.mk f
    congr 1
    apply Subtype.ext
    funext n
    simp only [pullbackZ1, LinearMap.coe_mk, AddHom.coe_mk, map_one, inv_one,
      MulEquiv.coe_toMonoidHom, MulAut.one_apply]
  map_mul' q₁ q₂ := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro f
    change Submodule.Quotient.mk (pullbackZ1 ((ψ (q₁ * q₂))⁻¹ : MulAut N).toMonoidHom k f) =
      Submodule.Quotient.mk (pullbackZ1 ((ψ q₁)⁻¹ : MulAut N).toMonoidHom k
        (pullbackZ1 ((ψ q₂)⁻¹ : MulAut N).toMonoidHom k f))
    congr 1
    apply Subtype.ext
    funext n
    simp only [pullbackZ1, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_inv_rev,
      MulEquiv.coe_toMonoidHom, MulAut.mul_apply]

/-- Induced left `Q`-action on `H^2(N, k)` for a group action `ψ : Q →* MulAut N`. -/
def actH2 {N Q : Type*} [Group N] [Group Q] (ψ : Q →* MulAut N) (k : Type*) [CommRing k] :
    Q →* Module.End k (H2 (trivAct N k)) where
  toFun q := pullbackH2 ((ψ q)⁻¹ : MulAut N).toMonoidHom k
  map_one' := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro f
    change Submodule.Quotient.mk (pullbackZ2 ((ψ 1)⁻¹ : MulAut N).toMonoidHom k f) =
      Submodule.Quotient.mk f
    congr 1
    apply Subtype.ext
    funext p
    simp only [pullbackZ2, LinearMap.coe_mk, AddHom.coe_mk, map_one, inv_one,
      MulEquiv.coe_toMonoidHom, MulAut.one_apply]
  map_mul' q₁ q₂ := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro f
    change Submodule.Quotient.mk (pullbackZ2 ((ψ (q₁ * q₂))⁻¹ : MulAut N).toMonoidHom k f) =
      Submodule.Quotient.mk (pullbackZ2 ((ψ q₁)⁻¹ : MulAut N).toMonoidHom k
        (pullbackZ2 ((ψ q₂)⁻¹ : MulAut N).toMonoidHom k f))
    congr 1
    apply Subtype.ext
    funext p
    simp only [pullbackZ2, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_inv_rev,
      MulEquiv.coe_toMonoidHom, MulAut.mul_apply]

/-! ### Part 3: Concrete Split Extensions `M_{16} = C_8 ⋊_5 C_2` and `D_8 = V_4 ⋊_{swap} C_2` -/

abbrev C2 := Multiplicative (ZMod 2)
abbrev C8 := Multiplicative (ZMod 8)
abbrev V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

def mul5Aut : MulAut C8 where
  toFun x := Multiplicative.ofAdd (5 * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (5 * Multiplicative.toAdd x)
  left_inv x := by
    show Multiplicative.ofAdd (5 * (5 * Multiplicative.toAdd x)) = x
    rw [← mul_assoc]
    have h5 : (5 : ZMod 8) * 5 = 1 := by decide
    rw [h5, one_mul, ofAdd_toAdd]
  right_inv x := by
    show Multiplicative.ofAdd (5 * (5 * Multiplicative.toAdd x)) = x
    rw [← mul_assoc]
    have h5 : (5 : ZMod 8) * 5 = 1 := by decide
    rw [h5, one_mul, ofAdd_toAdd]
  map_mul' x y := by
    show Multiplicative.ofAdd (5 * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (5 * Multiplicative.toAdd x) *
      Multiplicative.ofAdd (5 * Multiplicative.toAdd y)
    rw [mul_add, ofAdd_add]

def m16Act : C2 →* MulAut C8 where
  toFun q := if Multiplicative.toAdd q = 0 then 1 else mul5Aut
  map_one' := by simp
  map_mul' q₁ q₂ := by
    have hmul : mul5Aut * mul5Aut = 1 := by
      ext x
      exact mul5Aut.left_inv x
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hcases (Multiplicative.toAdd q₁) with h1 | h1 <;>
    rcases hcases (Multiplicative.toAdd q₂) with h2 | h2
    · have h12 : Multiplicative.toAdd (q₁ * q₂) = 0 := by rw [toAdd_mul, h1, h2]; decide
      simp [h1, h2, h12]
    · simp [h1, h2]
    · simp [h1, h2]
    · have h12 : Multiplicative.toAdd (q₁ * q₂) = 0 := by rw [toAdd_mul, h1, h2]; decide
      simp [h1, h2, h12, hmul]

abbrev M16 := C8 ⋊[m16Act] C2

def swapAut : MulAut V4 where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def d8Act : C2 →* MulAut V4 where
  toFun q := if Multiplicative.toAdd q = 0 then 1 else swapAut
  map_one' := by simp
  map_mul' q₁ q₂ := by
    have hmul : swapAut * swapAut = 1 := by ext x <;> rfl
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hcases (Multiplicative.toAdd q₁) with h1 | h1 <;>
    rcases hcases (Multiplicative.toAdd q₂) with h2 | h2
    · have h12 : Multiplicative.toAdd (q₁ * q₂) = 0 := by rw [toAdd_mul, h1, h2]; decide
      simp [h1, h2, h12]
    · simp [h1, h2]
    · simp [h1, h2]
    · have h12 : Multiplicative.toAdd (q₁ * q₂) = 0 := by rw [toAdd_mul, h1, h2]; decide
      simp [h1, h2, h12, hmul]

abbrev D8 := V4 ⋊[d8Act] C2

theorem main :
    -- Part 1: Refutation of the coalgebra coderivation degeneration mechanism over every field `k`
    (∀ (k : Type) [Field k],
      -- Coalgebra axioms (coassociativity, left/right counit, cocommutativity)
      ((TensorProduct.assoc k (PageE2 k) (PageE2 k) (PageE2 k)).toLinearMap ∘ₗ
          (comul k).rTensor (PageE2 k) ∘ₗ comul k =
        (comul k).lTensor (PageE2 k) ∘ₗ comul k) ∧
      ((TensorProduct.lid k (PageE2 k)).toLinearMap ∘ₗ
          (counit k).rTensor (PageE2 k) ∘ₗ comul k = LinearMap.id) ∧
      ((TensorProduct.rid k (PageE2 k)).toLinearMap ∘ₗ
          (counit k).lTensor (PageE2 k) ∘ₗ comul k = LinearMap.id) ∧
      ((TensorProduct.comm k (PageE2 k) (PageE2 k)).toLinearMap ∘ₗ comul k = comul k) ∧
      -- `diffE2 k` is a nonzero bidegree-`(-2, 1)` differential vanishing on base row and fiber col
      (diffE2 k ∘ₗ diffE2 k = 0) ∧
      (diffE2 k ≠ 0) ∧
      (counit k ∘ₗ diffE2 k = 0) ∧
      (∀ v ∈ baseRow k, diffE2 k v = 0) ∧
      (∀ v ∈ fiberCol k, diffE2 k v = 0) ∧
      (∀ a a' : Fin 2 × Fin 3, diffE2 k (basisVec k a) a' ≠ 0 →
        bidegP a' + 2 = bidegP a ∧ bidegQ a' = bidegQ a + 1) ∧
      -- Satisfies both ungraded and Koszul-signed coalgebra coderivation identities
      (comul k ∘ₗ diffE2 k =
        ((diffE2 k).rTensor (PageE2 k) + (diffE2 k).lTensor (PageE2 k)) ∘ₗ comul k) ∧
      (comul k ∘ₗ diffE2 k =
        ((diffE2 k).rTensor (PageE2 k) + TensorProduct.map (koszulSign k) (diffE2 k)) ∘ₗ comul k)) ∧
    -- Part 2: Counterexample to the proposed Leray-Hirsch variant via `BC_8 → BM_{16} → BC_2` over `𝔽_2`
    ((m16Act (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1) ∧
      (Function.Injective (pullbackH0 (SemidirectProduct.rightHom : M16 →* C2) (ZMod 2)) ∧
       Function.Injective (pullbackH1 (SemidirectProduct.rightHom : M16 →* C2) (ZMod 2)) ∧
       Function.Injective (pullbackH2 (SemidirectProduct.rightHom : M16 →* C2) (ZMod 2))) ∧
      (Module.finrank (ZMod 2) (H2 (actH0 m16Act (ZMod 2))) = 1 ∧
       Module.finrank (ZMod 2) (H1 (actH1 m16Act (ZMod 2))) = 1 ∧
       Module.finrank (ZMod 2) (H0 (actH2 m16Act (ZMod 2))) = 1) ∧
      (Module.finrank (ZMod 2) (H2 (trivAct M16 (ZMod 2))) = 2) ∧
      (pullbackH2 (SemidirectProduct.inl : C8 →* M16) (ZMod 2) = 0)) ∧
    -- Part 3: Nontrivial local-coefficient contrast via `BV_4 → BD_8 → BC_2` over `𝔽_2`
    ((actH1 d8Act (ZMod 2) (Multiplicative.ofAdd (1 : ZMod 2)) ≠ LinearMap.id) ∧
      (Function.Injective (pullbackH0 (SemidirectProduct.rightHom : D8 →* C2) (ZMod 2)) ∧
       Function.Injective (pullbackH1 (SemidirectProduct.rightHom : D8 →* C2) (ZMod 2)) ∧
       Function.Injective (pullbackH2 (SemidirectProduct.rightHom : D8 →* C2) (ZMod 2))) ∧
      (Module.finrank (ZMod 2) (H2 (actH0 d8Act (ZMod 2))) = 1 ∧
       Module.finrank (ZMod 2) (H1 (actH1 d8Act (ZMod 2))) = 0 ∧
       Module.finrank (ZMod 2) (H0 (actH2 d8Act (ZMod 2))) = 2) ∧
      (Module.finrank (ZMod 2) (H2 (trivAct D8 (ZMod 2))) = 3) ∧
      (LinearMap.range (pullbackH2 (SemidirectProduct.inl : V4 →* D8) (ZMod 2)) =
        H0 (actH2 d8Act (ZMod 2)))) := by
  sorry

end OMA.S_mo_248686
