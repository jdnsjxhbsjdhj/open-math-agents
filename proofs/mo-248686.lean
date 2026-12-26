import OMAStatements.S_mo_248686
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic

namespace OMA.P_mo_248686

open OMA.S_mo_248686
open scoped TensorProduct

/-! ### Part 1: Bigraded Coalgebra Counterexample -/

private lemma pageE2_decomp {k : Type*} [CommRing k] (v : PageE2 k) :
    v = ∑ a : Fin 2 × Fin 3, v a • basisVec k a := by
  funext b
  simp [basisVec, Pi.single_apply]

private lemma ext_pageE2 {k W : Type*} [CommRing k] [AddCommGroup W] [Module k W]
    {f g : PageE2 k →ₗ[k] W}
    (h : ∀ a : Fin 2 × Fin 3, f (basisVec k a) = g (basisVec k a)) : f = g := by
  apply LinearMap.ext
  intro v
  conv_lhs => rw [pageE2_decomp v]
  conv_rhs => rw [pageE2_decomp v]
  simp only [map_sum, map_smul, h]

private lemma comul_basisVec {k : Type*} [CommRing k] (a : Fin 2 × Fin 3) :
    comul k (basisVec k a) = comulBasis k a := by
  simp [comul, basisVec, Pi.single_apply]

private lemma counit_basisVec {k : Type*} [CommRing k] (a : Fin 2 × Fin 3) :
    counit k (basisVec k a) = if a = (0, 0) then 1 else 0 := by
  simp only [counit, LinearMap.coe_mk, AddHom.coe_mk, basisVec, Pi.single_apply, eq_comm]

private lemma diffE2_basisVec {k : Type*} [CommRing k] (a : Fin 2 × Fin 3) :
    diffE2 k (basisVec k a) = if a = (1, 1) then basisVec k (0, 2) else 0 := by
  simp only [diffE2, LinearMap.coe_mk, AddHom.coe_mk, basisVec, Pi.single_apply, eq_comm]
  split_ifs <;> simp

private lemma koszulSign_basisVec {k : Type*} [CommRing k] (a : Fin 2 × Fin 3) :
    koszulSign k (basisVec k a) = ((-1 : k) ^ (bidegP a + bidegQ a)) • basisVec k a := by
  funext b
  simp only [koszulSign, LinearMap.coe_mk, AddHom.coe_mk, basisVec, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma part1_coalgebra (k : Type) [Field k] :
    ((TensorProduct.assoc k (PageE2 k) (PageE2 k) (PageE2 k)).toLinearMap ∘ₗ
        (comul k).rTensor (PageE2 k) ∘ₗ comul k =
      (comul k).lTensor (PageE2 k) ∘ₗ comul k) ∧
    ((TensorProduct.lid k (PageE2 k)).toLinearMap ∘ₗ
        (counit k).rTensor (PageE2 k) ∘ₗ comul k = LinearMap.id) ∧
    ((TensorProduct.rid k (PageE2 k)).toLinearMap ∘ₗ
        (counit k).lTensor (PageE2 k) ∘ₗ comul k = LinearMap.id) ∧
    ((TensorProduct.comm k (PageE2 k) (PageE2 k)).toLinearMap ∘ₗ comul k = comul k) ∧
    (diffE2 k ∘ₗ diffE2 k = 0) ∧
    (diffE2 k ≠ 0) ∧
    (counit k ∘ₗ diffE2 k = 0) ∧
    (∀ v ∈ baseRow k, diffE2 k v = 0) ∧
    (∀ v ∈ fiberCol k, diffE2 k v = 0) ∧
    (∀ a a' : Fin 2 × Fin 3, diffE2 k (basisVec k a) a' ≠ 0 →
      bidegP a' + 2 = bidegP a ∧ bidegQ a' = bidegQ a + 1) ∧
    (comul k ∘ₗ diffE2 k =
      ((diffE2 k).rTensor (PageE2 k) + (diffE2 k).lTensor (PageE2 k)) ∘ₗ comul k) ∧
    (comul k ∘ₗ diffE2 k =
      ((diffE2 k).rTensor (PageE2 k) + TensorProduct.map (koszulSign k) (diffE2 k)) ∘ₗ comul k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Coassociativity
    apply ext_pageE2
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [LinearMap.comp_apply, comul_basisVec, comulBasis, map_add,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
        TensorProduct.assoc_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul] <;>
      abel
  · -- Left counit
    apply ext_pageE2
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [comul_basisVec, comulBasis, counit_basisVec,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  · -- Right counit
    apply ext_pageE2
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [comul_basisVec, comulBasis, counit_basisVec,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  · -- Cocommutativity
    apply ext_pageE2
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp only [LinearMap.comp_apply, comul_basisVec, comulBasis, map_add,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul] <;>
      abel
  · -- d ∘ d = 0
    apply ext_pageE2
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [diffE2_basisVec]
  · -- d ≠ 0
    intro h0
    have h1 : diffE2 k (basisVec k (1, 1)) (0, 2) = 0 := by rw [h0]; rfl
    rw [diffE2_basisVec] at h1
    simp [basisVec] at h1
  · -- ε ∘ d = 0
    apply ext_pageE2
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [diffE2_basisVec, counit_basisVec]
  · -- vanishes on baseRow
    intro v hv
    have h11 : v (1, 1) = 0 := hv (1, 1) (by decide)
    simp [diffE2, h11]
  · -- vanishes on fiberCol
    intro v hv
    have h11 : v (1, 1) = 0 := hv (1, 1) (by decide)
    simp [diffE2, h11]
  · -- bidegree (-2, 1)
    intro a a' hne
    have ha : a = (1, 1) := by
      by_contra h
      rw [diffE2_basisVec, if_neg h] at hne
      exact hne rfl
    subst ha
    rw [diffE2_basisVec, if_pos rfl] at hne
    have ha' : a' = (0, 2) := by
      by_contra h
      exact hne (by simp [basisVec, h])
    subst ha'
    decide
  · -- ungraded coderivation
    apply ext_pageE2
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [comul_basisVec, comulBasis, diffE2_basisVec, map_add,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul]
  · -- Koszul-graded coderivation
    apply ext_pageE2
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [comul_basisVec, comulBasis, diffE2_basisVec, koszulSign_basisVec, bidegP, bidegQ,
        map_add, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul]

/-! ### General Helpers for Group Cohomology over `ZMod 2` -/

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc a = a + (a + b) := by rw [h, add_zero]
    _ = (a + a) + b := by ring
    _ = b := by rw [zmod2_add_self, zero_add]

private lemma zmod2_eq_add_add_left (a b : ZMod 2) : a = b + (a + b) := by
  rw [add_left_comm, zmod2_add_self, add_zero]

private lemma zmod2_add_self_cancel_left (a b : ZMod 2) : a + b + a = b := by
  rw [add_comm a b, add_assoc, zmod2_add_self, add_zero]

private lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma zmod2_neg_eq_self (x : ZMod 2) : -x = x := by
  exact zmod2_eq_of_add_eq_zero (by ring)

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma zmod4_neg_eq_three_mul (k : ZMod 4) : -k = 3 * k := by
  fin_cases k <;> decide

private lemma finrank_zmod2_self : Module.finrank (ZMod 2) (ZMod 2) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Module.finrank_self (ZMod 2)

private lemma finrank_zmod2_prod {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N]
    [Module.Finite (ZMod 2) M] [Module.Finite (ZMod 2) N] :
    Module.finrank (ZMod 2) (M × N) =
      Module.finrank (ZMod 2) M + Module.finrank (ZMod 2) N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Module.finrank_prod

private lemma pullbackH0_injective_of_section {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (_σ : Q →* G) (_h : π.comp _σ = MonoidHom.id Q) (k : Type*) [CommRing k] :
    Function.Injective (pullbackH0 π k) := by
  intro x y hxy
  apply Subtype.ext
  exact congrArg (fun z : H0 (trivAct G k) => z.1) hxy

private lemma pullbackH1_injective_of_section {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (σ : Q →* G) (h : π.comp σ = MonoidHom.id Q) (k : Type*) [CommRing k] :
    Function.Injective (pullbackH1 π k) := by
  have hcomp : (pullbackH1 σ k).comp (pullbackH1 π k) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro f
    change Submodule.Quotient.mk (pullbackZ1 σ k (pullbackZ1 π k f)) = Submodule.Quotient.mk f
    congr 1
    apply Subtype.ext
    funext q
    change f.1 (π (σ q)) = f.1 q
    have hq : π (σ q) = q := DFunLike.congr_fun h q
    rw [hq]
  exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun hcomp x)

private lemma pullbackH2_injective_of_section {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (σ : Q →* G) (h : π.comp σ = MonoidHom.id Q) (k : Type*) [CommRing k] :
    Function.Injective (pullbackH2 π k) := by
  have hcomp : (pullbackH2 σ k).comp (pullbackH2 π k) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro f
    change Submodule.Quotient.mk (pullbackZ2 σ k (pullbackZ2 π k f)) = Submodule.Quotient.mk f
    congr 1
    apply Subtype.ext
    funext p
    change f.1 (π (σ p.1), π (σ p.2)) = f.1 p
    have h1 : π (σ p.1) = p.1 := DFunLike.congr_fun h p.1
    have h2 : π (σ p.2) = p.2 := DFunLike.congr_fun h p.2
    rw [h1, h2]
  exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun hcomp x)

/-- Build `H2 ρ ≃ₗ[k] W` from a surjective linear invariant `Φ : Z2 ρ →ₗ[k] W` with `ker Φ = range (d1 ρ)`. -/
private noncomputable def h2EquivOfInvariant {G k M W : Type*}
    [Group G] [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup W] [Module k W]
    {ρ : G →* Module.End k M} (Φ : Z2 ρ →ₗ[k] W)
    (hker_le : LinearMap.range (d1 ρ) ≤ LinearMap.ker Φ)
    (hle_ker : LinearMap.ker Φ ≤ LinearMap.range (d1 ρ))
    (hsurj : Function.Surjective Φ) : H2 ρ ≃ₗ[k] W :=
  LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.range (d1 ρ)) Φ hker_le)
    ⟨by
      intro x y
      refine Submodule.Quotient.induction_on _ x fun f => ?_
      refine Submodule.Quotient.induction_on _ y fun g => ?_
      intro h
      rw [Submodule.Quotient.eq]
      exact hle_ker (by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact h),
     by
      intro w
      rcases hsurj w with ⟨f, rfl⟩
      exact ⟨Submodule.Quotient.mk f, rfl⟩⟩

/-! ### Central Extension Construction for `Z2 (trivAct G (ZMod 2))` -/

private lemma cocycle2_eq {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2))) (g h l : G) :
    f.1 (h, l) + f.1 (g * h, l) + f.1 (g, h * l) + f.1 (g, h) = 0 := by
  have hf := f.2 g h l
  change f.1 (h, l) - f.1 (g * h, l) + f.1 (g, h * l) - f.1 (g, h) = 0 at hf
  simpa only [zmod2_sub_eq_add] using hf

private lemma cocycle2_one_right {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2))) (g : G) :
    f.1 (g, 1) = f.1 (1, 1) := by
  have h := cocycle2_eq f g 1 1
  simp only [mul_one] at h
  have : f.1 (1, 1) + f.1 (g, 1) + (f.1 (g, 1) + f.1 (g, 1)) = 0 := by
    linear_combination h
  rw [zmod2_add_self, add_zero] at this
  calc f.1 (g, 1) = f.1 (g, 1) + (f.1 (1, 1) + f.1 (g, 1)) := by rw [this, add_zero]
    _ = f.1 (1, 1) + (f.1 (g, 1) + f.1 (g, 1)) := by ring
    _ = f.1 (1, 1) := by rw [zmod2_add_self, add_zero]

private lemma cocycle2_one_left {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2))) (g : G) :
    f.1 (1, g) = f.1 (1, 1) := by
  have h := cocycle2_eq f 1 1 g
  simp only [one_mul] at h
  have : (f.1 (1, g) + f.1 (1, g)) + f.1 (1, g) + f.1 (1, 1) = 0 := by
    linear_combination h
  rw [zmod2_add_self, zero_add] at this
  calc f.1 (1, g) = f.1 (1, g) + (f.1 (1, g) + f.1 (1, 1)) := by rw [this, add_zero]
    _ = (f.1 (1, g) + f.1 (1, g)) + f.1 (1, 1) := by ring
    _ = f.1 (1, 1) := by rw [zmod2_add_self, zero_add]

private def extMul {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2)))
    (x y : G × ZMod 2) : G × ZMod 2 :=
  (x.1 * y.1, x.2 + y.2 + f.1 (x.1, y.1))

private def extOne {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2))) : G × ZMod 2 :=
  (1, f.1 (1, 1))

private lemma extMul_assoc {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2)))
    (x y z : G × ZMod 2) :
    extMul f (extMul f x y) z = extMul f x (extMul f y z) := by
  apply Prod.ext
  · exact mul_assoc x.1 y.1 z.1
  · change x.2 + y.2 + f.1 (x.1, y.1) + z.2 + f.1 (x.1 * y.1, z.1) =
      x.2 + (y.2 + z.2 + f.1 (y.1, z.1)) + f.1 (x.1, y.1 * z.1)
    have hf := cocycle2_eq f x.1 y.1 z.1
    have hsum : f.1 (x.1, y.1) + f.1 (x.1 * y.1, z.1) =
        f.1 (y.1, z.1) + f.1 (x.1, y.1 * z.1) := by
      exact zmod2_eq_of_add_eq_zero (by linear_combination hf)
    linear_combination hsum

private lemma extMul_one_right {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2)))
    (x : G × ZMod 2) : extMul f x (extOne f) = x := by
  apply Prod.ext
  · exact mul_one x.1
  · change x.2 + f.1 (1, 1) + f.1 (x.1, 1) = x.2
    rw [cocycle2_one_right f x.1, add_assoc, zmod2_add_self, add_zero]

private lemma extMul_one_left {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2)))
    (x : G × ZMod 2) : extMul f (extOne f) x = x := by
  apply Prod.ext
  · exact one_mul x.1
  · change f.1 (1, 1) + x.2 + f.1 (1, x.1) = x.2
    rw [cocycle2_one_left f x.1, add_comm (f.1 (1, 1)) x.2, add_assoc, zmod2_add_self, add_zero]

private def extPow {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2)))
    (x : G × ZMod 2) : ℕ → G × ZMod 2
  | 0 => extOne f
  | n + 1 => extMul f (extPow f x n) x

private lemma extPow_add {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2)))
    (x : G × ZMod 2) (m n : ℕ) :
    extPow f x (m + n) = extMul f (extPow f x m) (extPow f x n) := by
  induction n with
  | zero => simp [extPow, extMul_one_right]
  | succ n ih =>
    rw [Nat.add_succ, extPow, ih, extPow, extMul_assoc]

private lemma extPow_mul {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2)))
    (x : G × ZMod 2) (m n : ℕ) :
    extPow f x (m * n) = extPow f (extPow f x m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, extPow_add, ih, extPow]

private lemma extPow_one {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2)))
    (x : G × ZMod 2) : extPow f x 1 = x := by
  simp [extPow, extMul_one_left]

private lemma extPow_mod {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2)))
    (x : G × ZMod 2) {d : ℕ} (hd : extPow f x d = extOne f) (n : ℕ) :
    extPow f x n = extPow f x (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d]
  rw [extPow_add, extPow_mul, hd]
  have h1 : ∀ k, extPow f (extOne f) k = extOne f := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [extPow, ih, extMul_one_left]
  rw [h1, extMul_one_left]

private lemma mem_range_d1_of_section {G : Type*} [Group G] (f : Z2 (trivAct G (ZMod 2)))
    (ψ : G → G × ZMod 2)
    (h1 : ∀ g, (ψ g).1 = g)
    (h2 : ∀ g h, ψ (g * h) = extMul f (ψ g) (ψ h)) :
    f ∈ LinearMap.range (d1 (trivAct G (ZMod 2))) := by
  refine ⟨fun g => (ψ g).2, ?_⟩
  apply Subtype.ext
  funext ⟨g, h⟩
  change (ψ h).2 - (ψ (g * h)).2 + (ψ g).2 = f.1 (g, h)
  have hgh := congrArg Prod.snd (h2 g h)
  change (ψ (g * h)).2 = (ψ g).2 + (ψ h).2 + f.1 ((ψ g).1, (ψ h).1) at hgh
  rw [h1 g, h1 h] at hgh
  rw [zmod2_sub_eq_add, hgh]
  have hself1 := zmod2_add_self (ψ g).2
  have hself2 := zmod2_add_self (ψ h).2
  linear_combination hself1 + hself2

/-! ### `H^0`, `H^1`, `H^2` of `C2` and `C8` over `ZMod 2` -/

private lemma d0_triv_eq_zero {G : Type*} [Group G] :
    d0 (trivAct G (ZMod 2)) = 0 := by
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  funext g
  change m - m = 0
  exact sub_self m

/-- Transfer `H2` along an equivariant linear equivalence of coefficient modules (trivial action). -/
private noncomputable def h2TrivIso {G M₁ M₂ : Type*} [Group G]
    [AddCommGroup M₁] [Module (ZMod 2) M₁] [AddCommGroup M₂] [Module (ZMod 2) M₂]
    (ρ₁ : G →* Module.End (ZMod 2) M₁) (ρ₂ : G →* Module.End (ZMod 2) M₂)
    (e : M₁ ≃ₗ[ZMod 2] M₂)
    (heq : ∀ g m, e (ρ₁ g m) = ρ₂ g (e m)) : H2 ρ₁ ≃ₗ[ZMod 2] H2 ρ₂ := by
  let fZ : Z2 ρ₁ →ₗ[ZMod 2] Z2 ρ₂ :=
    { toFun := fun f => ⟨fun p => e (f.1 p), fun g h l => by
        have hf := f.2 g h l
        have := congrArg e hf
        simpa only [map_sub, map_add, map_zero, heq] using this⟩
      map_add' := fun u v => by apply Subtype.ext; funext p; exact map_add e _ _
      map_smul' := fun c v => by apply Subtype.ext; funext p; exact map_smul e _ _ }
  let gZ : Z2 ρ₂ →ₗ[ZMod 2] Z2 ρ₁ :=
    { toFun := fun f => ⟨fun p => e.symm (f.1 p), fun g h l => by
        have hf := f.2 g h l
        have heq' : ∀ g m, e.symm (ρ₂ g m) = ρ₁ g (e.symm m) := fun g m => by
          apply e.injective; rw [e.apply_symm_apply, heq, e.apply_symm_apply]
        have := congrArg e.symm hf
        simpa only [map_sub, map_add, map_zero, heq'] using this⟩
      map_add' := fun u v => by apply Subtype.ext; funext p; exact map_add e.symm _ _
      map_smul' := fun c v => by apply Subtype.ext; funext p; exact map_smul e.symm _ _ }
  let fH : H2 ρ₁ →ₗ[ZMod 2] H2 ρ₂ :=
    Submodule.mapQ _ _ fZ (by
      rintro _ ⟨α, rfl⟩
      refine ⟨fun g => e (α g), ?_⟩
      apply Subtype.ext; funext p
      change ρ₂ p.1 (e (α p.2)) - e (α (p.1 * p.2)) + e (α p.1) =
        e (ρ₁ p.1 (α p.2) - α (p.1 * p.2) + α p.1)
      rw [map_add, map_sub, heq])
  let gH : H2 ρ₂ →ₗ[ZMod 2] H2 ρ₁ :=
    Submodule.mapQ _ _ gZ (by
      rintro _ ⟨α, rfl⟩
      refine ⟨fun g => e.symm (α g), ?_⟩
      have heq' : ∀ g m, e.symm (ρ₂ g m) = ρ₁ g (e.symm m) := fun g m => by
        apply e.injective; rw [e.apply_symm_apply, heq, e.apply_symm_apply]
      apply Subtype.ext; funext p
      change ρ₁ p.1 (e.symm (α p.2)) - e.symm (α (p.1 * p.2)) + e.symm (α p.1) =
        e.symm (ρ₂ p.1 (α p.2) - α (p.1 * p.2) + α p.1)
      rw [map_add, map_sub, heq'])
  refine LinearEquiv.ofLinear fH gH ?_ ?_
  · apply LinearMap.ext; intro x
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    change Submodule.Quotient.mk (fZ (gZ f)) = Submodule.Quotient.mk f
    congr 1; apply Subtype.ext; funext p; exact e.apply_symm_apply _
  · apply LinearMap.ext; intro x
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    change Submodule.Quotient.mk (gZ (fZ f)) = Submodule.Quotient.mk f
    congr 1; apply Subtype.ext; funext p; exact e.symm_apply_apply _

private noncomputable def h1Iso {G M₁ M₂ : Type*} [Group G]
    [AddCommGroup M₁] [Module (ZMod 2) M₁] [AddCommGroup M₂] [Module (ZMod 2) M₂]
    (ρ₁ : G →* Module.End (ZMod 2) M₁) (ρ₂ : G →* Module.End (ZMod 2) M₂)
    (e : M₁ ≃ₗ[ZMod 2] M₂)
    (heq : ∀ g m, e (ρ₁ g m) = ρ₂ g (e m)) : H1 ρ₁ ≃ₗ[ZMod 2] H1 ρ₂ := by
  let fZ : Z1 ρ₁ →ₗ[ZMod 2] Z1 ρ₂ :=
    { toFun := fun f => ⟨fun g => e (f.1 g), fun g h => by
        have := congrArg e (f.2 g h)
        simpa only [map_add, heq] using this⟩
      map_add' := fun u v => by apply Subtype.ext; funext g; exact map_add e _ _
      map_smul' := fun c v => by apply Subtype.ext; funext g; exact map_smul e _ _ }
  let gZ : Z1 ρ₂ →ₗ[ZMod 2] Z1 ρ₁ :=
    { toFun := fun f => ⟨fun g => e.symm (f.1 g), fun g h => by
        have heq' : ∀ g m, e.symm (ρ₂ g m) = ρ₁ g (e.symm m) := fun g m => by
          apply e.injective; rw [e.apply_symm_apply, heq, e.apply_symm_apply]
        have := congrArg e.symm (f.2 g h)
        simpa only [map_add, heq'] using this⟩
      map_add' := fun u v => by apply Subtype.ext; funext g; exact map_add e.symm _ _
      map_smul' := fun c v => by apply Subtype.ext; funext g; exact map_smul e.symm _ _ }
  let fH : H1 ρ₁ →ₗ[ZMod 2] H1 ρ₂ :=
    Submodule.mapQ _ _ fZ (by
      rintro _ ⟨m, rfl⟩
      refine ⟨e m, ?_⟩
      apply Subtype.ext; funext g
      change ρ₂ g (e m) - e m = e (ρ₁ g m - m)
      rw [map_sub, heq])
  let gH : H1 ρ₂ →ₗ[ZMod 2] H1 ρ₁ :=
    Submodule.mapQ _ _ gZ (by
      rintro _ ⟨m, rfl⟩
      refine ⟨e.symm m, ?_⟩
      have heq' : ∀ g m, e.symm (ρ₂ g m) = ρ₁ g (e.symm m) := fun g m => by
        apply e.injective; rw [e.apply_symm_apply, heq, e.apply_symm_apply]
      apply Subtype.ext; funext g
      change ρ₁ g (e.symm m) - e.symm m = e.symm (ρ₂ g m - m)
      rw [map_sub, heq'])
  refine LinearEquiv.ofLinear fH gH ?_ ?_
  · apply LinearMap.ext; intro x
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    change Submodule.Quotient.mk (fZ (gZ f)) = Submodule.Quotient.mk f
    congr 1; apply Subtype.ext; funext g; exact e.apply_symm_apply _
  · apply LinearMap.ext; intro x
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    change Submodule.Quotient.mk (gZ (fZ f)) = Submodule.Quotient.mk f
    congr 1; apply Subtype.ext; funext g; exact e.symm_apply_apply _

private noncomputable def h2C2Equiv : H2 (trivAct C2 (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 := by
  let g1 : C2 := Multiplicative.ofAdd (1 : ZMod 2)
  let Φ : Z2 (trivAct C2 (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f => f.1 (g1, g1) + f.1 (1, 1)
      map_add' := fun u v => by
        change (u.1 (g1, g1) + v.1 (g1, g1)) + (u.1 (1, 1) + v.1 (1, 1)) =
          (u.1 (g1, g1) + u.1 (1, 1)) + (v.1 (g1, g1) + v.1 (1, 1))
        ring
      map_smul' := fun c v => by
        change c * v.1 (g1, g1) + c * v.1 (1, 1) = c * (v.1 (g1, g1) + v.1 (1, 1))
        ring }
  refine h2EquivOfInvariant Φ ?_ ?_ ?_
  · rintro _ ⟨α, rfl⟩
    change (α g1 - α (g1 * g1) + α g1) + (α 1 - α (1 * 1) + α 1) = 0
    have hg1 : g1 * g1 = 1 := by
      change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
      congr 1
    rw [hg1, mul_one]
    simp only [zmod2_sub_eq_add]
    have h1 := zmod2_add_self (α g1)
    have h2 := zmod2_add_self (α 1)
    linear_combination h1 + 2 * h2
  · intro f hf
    change f.1 (g1, g1) + f.1 (1, 1) = 0 at hf
    have hf' : f.1 (g1, g1) = f.1 (1, 1) := zmod2_eq_of_add_eq_zero hf
    let x : C2 × ZMod 2 := (g1, 0)
    have hx2 : extPow f x 2 = extOne f := by
      apply Prod.ext
      · change 1 * g1 * g1 = 1
        rw [one_mul]
        change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
        congr 1
      · change f.1 (1, 1) + 0 + f.1 (1, g1) + 0 + f.1 (1 * g1, g1) = f.1 (1, 1)
        rw [one_mul, cocycle2_one_left f g1, hf', add_zero, add_zero, zmod2_add_self, zero_add]
    refine mem_range_d1_of_section f (fun q => extPow f x (Multiplicative.toAdd q).val) ?_ ?_
    · intro q
      have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hcases (Multiplicative.toAdd q) with hq | hq
      · have hq' : q = 1 := by simpa using congrArg Multiplicative.ofAdd hq
        subst hq'; rfl
      · have hq' : q = g1 := by simpa [g1] using congrArg Multiplicative.ofAdd hq
        subst hq'
        have hv1 : (Multiplicative.toAdd g1).val = 1 := rfl
        rw [hv1, extPow_one]
    · intro q₁ q₂
      rw [← extPow_add]
      have hval : ((Multiplicative.toAdd (q₁ * q₂)).val) =
          ((Multiplicative.toAdd q₁).val + (Multiplicative.toAdd q₂).val) % 2 := by
        rw [toAdd_mul, ZMod.val_add]
      rw [hval, ← extPow_mod f x hx2]
  · intro w
    let c : Z2 (trivAct C2 (ZMod 2)) :=
      ⟨fun p => w * (Multiplicative.toAdd p.1 * Multiplicative.toAdd p.2), fun g h l => by
        change w * (Multiplicative.toAdd h * Multiplicative.toAdd l) -
          w * (Multiplicative.toAdd (g * h) * Multiplicative.toAdd l) +
          w * (Multiplicative.toAdd g * Multiplicative.toAdd (h * l)) -
          w * (Multiplicative.toAdd g * Multiplicative.toAdd h) = 0
        rw [toAdd_mul, toAdd_mul]; ring⟩
    refine ⟨c, ?_⟩
    change w * ((1 : ZMod 2) * 1) + w * ((0 : ZMod 2) * 0) = w
    ring

private noncomputable def h1C2Equiv : H1 (trivAct C2 (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 := by
  let g1 : C2 := Multiplicative.ofAdd (1 : ZMod 2)
  let Φ : Z1 (trivAct C2 (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f => f.1 g1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.range (d0 (trivAct C2 (ZMod 2)))) Φ
    (by rw [d0_triv_eq_zero, LinearMap.range_zero]; exact bot_le)) ⟨?_, ?_⟩
  · intro x y
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    refine Submodule.Quotient.induction_on _ y fun g => ?_
    intro h
    rw [Submodule.Quotient.eq, d0_triv_eq_zero, LinearMap.range_zero, Submodule.mem_bot,
      sub_eq_zero]
    have hfg : f.1 g1 = g.1 g1 := h
    apply Subtype.ext; funext q
    rcases zmod2_cases (Multiplicative.toAdd q) with hq | hq
    · have hq' : q = 1 := by simpa using congrArg Multiplicative.ofAdd hq
      subst hq'
      have hf1 : f.1 1 = 0 := by
        have h1 := f.2 1 1
        change f.1 (1 * 1) = f.1 1 + f.1 1 at h1
        rw [mul_one, zmod2_add_self] at h1; exact h1
      have hg1 : g.1 1 = 0 := by
        have h1 := g.2 1 1
        change g.1 (1 * 1) = g.1 1 + g.1 1 at h1
        rw [mul_one, zmod2_add_self] at h1; exact h1
      rw [hf1, hg1]
    · have hq' : q = g1 := by simpa [g1] using congrArg Multiplicative.ofAdd hq
      subst hq'; exact hfg
  · intro w
    let c : Z1 (trivAct C2 (ZMod 2)) :=
      ⟨fun q => w * Multiplicative.toAdd q, fun g h => by
        change w * Multiplicative.toAdd (g * h) = w * Multiplicative.toAdd h + w * Multiplicative.toAdd g
        rw [toAdd_mul]; ring⟩
    exact ⟨Submodule.Quotient.mk c, by change w * (1 : ZMod 2) = w; ring⟩

private noncomputable def h1C8Equiv : H1 (trivAct C8 (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 := by
  let a : C8 := Multiplicative.ofAdd (1 : ZMod 8)
  let Φ : Z1 (trivAct C8 (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f => f.1 a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.range (d0 (trivAct C8 (ZMod 2)))) Φ
    (by rw [d0_triv_eq_zero, LinearMap.range_zero]; exact bot_le)) ⟨?_, ?_⟩
  · intro x y
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    refine Submodule.Quotient.induction_on _ y fun g => ?_
    intro h
    rw [Submodule.Quotient.eq, d0_triv_eq_zero, LinearMap.range_zero, Submodule.mem_bot]
    set k := f - g
    have hf : k.1 a = 0 := by
      change f.1 a - g.1 a = 0
      exact sub_eq_zero.mpr h
    apply Subtype.ext; funext u
    have hpow : ∀ n : ℕ, k.1 (Multiplicative.ofAdd (n : ZMod 8)) = (n : ZMod 2) * k.1 a := by
      intro n; induction n with
      | zero =>
        have h1 := k.2 1 1
        change k.1 (1 * 1) = k.1 1 + k.1 1 at h1
        rw [mul_one, zmod2_add_self] at h1
        simpa using h1
      | succ n ih =>
        have hadd : Multiplicative.ofAdd ((n + 1 : ℕ) : ZMod 8) =
            Multiplicative.ofAdd (n : ZMod 8) * a := by
          rw [Nat.cast_succ, ofAdd_add]
        rw [hadd]
        have h2 := k.2 (Multiplicative.ofAdd (n : ZMod 8)) a
        change k.1 (Multiplicative.ofAdd (n : ZMod 8) * a) =
          k.1 a + k.1 (Multiplicative.ofAdd (n : ZMod 8)) at h2
        rw [h2, ih, Nat.cast_succ]; ring
    have hu : u = Multiplicative.ofAdd ((Multiplicative.toAdd u).val : ZMod 8) := by
      rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
    rw [hu, hpow, hf, mul_zero]; rfl
  · intro w
    let c : Z1 (trivAct C8 (ZMod 2)) :=
      ⟨fun x => w * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd x),
       fun g h => by
        change w * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd (g * h)) =
          w * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd h) +
          w * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd g)
        rw [toAdd_mul, map_add]; ring⟩
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    change w * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (1 : ZMod 8) = w
    rw [map_one, mul_one]

private lemma extPow_c8_val (f : Z2 (trivAct C8 (ZMod 2))) (n : ℕ) :
    (extPow f (Multiplicative.ofAdd (1 : ZMod 8), 0) n).1 =
      Multiplicative.ofAdd (n : ZMod 8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [extPow, extMul, ih, Nat.cast_succ, ofAdd_add]

private noncomputable def h2C8Equiv : H2 (trivAct C8 (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 := by
  let a : C8 := Multiplicative.ofAdd (1 : ZMod 8)
  let a_k : ZMod 8 → C8 := fun k => Multiplicative.ofAdd k
  let Φ : Z2 (trivAct C8 (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f =>
        f.1 (1, 1) + f.1 (a_k 1, a) + f.1 (a_k 2, a) + f.1 (a_k 3, a) +
        f.1 (a_k 4, a) + f.1 (a_k 5, a) + f.1 (a_k 6, a) + f.1 (a_k 7, a)
      map_add' := fun u v => by
        change (u.1 (1, 1) + v.1 (1, 1)) + (u.1 (a_k 1, a) + v.1 (a_k 1, a)) +
          (u.1 (a_k 2, a) + v.1 (a_k 2, a)) + (u.1 (a_k 3, a) + v.1 (a_k 3, a)) +
          (u.1 (a_k 4, a) + v.1 (a_k 4, a)) + (u.1 (a_k 5, a) + v.1 (a_k 5, a)) +
          (u.1 (a_k 6, a) + v.1 (a_k 6, a)) + (u.1 (a_k 7, a) + v.1 (a_k 7, a)) = _
        ring
      map_smul' := fun c v => by
        change c * v.1 (1, 1) + c * v.1 (a_k 1, a) + c * v.1 (a_k 2, a) + c * v.1 (a_k 3, a) +
          c * v.1 (a_k 4, a) + c * v.1 (a_k 5, a) + c * v.1 (a_k 6, a) + c * v.1 (a_k 7, a) =
          c * (v.1 (1, 1) + v.1 (a_k 1, a) + v.1 (a_k 2, a) + v.1 (a_k 3, a) +
          v.1 (a_k 4, a) + v.1 (a_k 5, a) + v.1 (a_k 6, a) + v.1 (a_k 7, a))
        ring }
  refine h2EquivOfInvariant Φ ?_ ?_ ?_
  · rintro _ ⟨α, rfl⟩
    change (α 1 - α (1 * 1) + α 1) +
      (α a - α (a_k 1 * a) + α (a_k 1)) +
      (α a - α (a_k 2 * a) + α (a_k 2)) +
      (α a - α (a_k 3 * a) + α (a_k 3)) +
      (α a - α (a_k 4 * a) + α (a_k 4)) +
      (α a - α (a_k 5 * a) + α (a_k 5)) +
      (α a - α (a_k 6 * a) + α (a_k 6)) +
      (α a - α (a_k 7 * a) + α (a_k 7)) = 0
    have h1 : a_k 1 = a := rfl
    have h2 : a_k 1 * a = a_k 2 := by rw [← ofAdd_add]; rfl
    have h3 : a_k 2 * a = a_k 3 := by rw [← ofAdd_add]; rfl
    have h4 : a_k 3 * a = a_k 4 := by rw [← ofAdd_add]; rfl
    have h5 : a_k 4 * a = a_k 5 := by rw [← ofAdd_add]; rfl
    have h6 : a_k 5 * a = a_k 6 := by rw [← ofAdd_add]; rfl
    have h7 : a_k 6 * a = a_k 7 := by rw [← ofAdd_add]; rfl
    have h8 : a_k 7 * a = 1 := by
      change Multiplicative.ofAdd ((7 : ZMod 8) + 1) = Multiplicative.ofAdd 0
      congr 1
    rw [mul_one, h2, h3, h4, h5, h6, h7, h8, h1]
    simp only [zmod2_sub_eq_add]
    have s0 := zmod2_add_self (α 1)
    have s1 := zmod2_add_self (α a)
    have s2 := zmod2_add_self (α (a_k 2))
    have s3 := zmod2_add_self (α (a_k 3))
    have s4 := zmod2_add_self (α (a_k 4))
    have s5 := zmod2_add_self (α (a_k 5))
    have s6 := zmod2_add_self (α (a_k 6))
    have s7 := zmod2_add_self (α (a_k 7))
    linear_combination 2 * s0 + 4 * s1 + s2 + s3 + s4 + s5 + s6 + s7
  · intro f hf
    change f.1 (1, 1) + f.1 (a_k 1, a) + f.1 (a_k 2, a) + f.1 (a_k 3, a) +
      f.1 (a_k 4, a) + f.1 (a_k 5, a) + f.1 (a_k 6, a) + f.1 (a_k 7, a) = 0 at hf
    let x : C8 × ZMod 2 := (a, 0)
    have hx8 : extPow f x 8 = extOne f := by
      apply Prod.ext
      · rw [extPow_c8_val]; rfl
      · have hcalc : (extPow f x 8).2 =
            f.1 (a_k 1, a) + f.1 (a_k 2, a) + f.1 (a_k 3, a) +
            f.1 (a_k 4, a) + f.1 (a_k 5, a) + f.1 (a_k 6, a) + f.1 (a_k 7, a) := by
          have hm : ∀ k : ℕ, (extPow f x k).1 = a_k (k : ZMod 8) := extPow_c8_val f
          have hstep : ∀ k : ℕ, (extPow f x (k + 1)).2 = (extPow f x k).2 + f.1 (a_k (k : ZMod 8), a) := by
            intro k
            change (extPow f x k).2 + 0 + f.1 ((extPow f x k).1, a) = _
            rw [add_zero, hm k]
          rw [hstep 7, hstep 6, hstep 5, hstep 4, hstep 3, hstep 2, hstep 1, hstep 0]
          have h0 : (extPow f x 0).2 = f.1 (1, 1) := rfl
          have hm0 : a_k ((0 : ℕ) : ZMod 8) = 1 := rfl
          rw [h0, hm0, cocycle2_one_left f a, zmod2_add_self, zero_add]
          simp only [Nat.cast_one, Nat.cast_ofNat]
        change (extPow f x 8).2 = f.1 (1, 1)
        rw [hcalc]
        exact zmod2_eq_of_add_eq_zero (by linear_combination hf)
    refine mem_range_d1_of_section f (fun q => extPow f x (Multiplicative.toAdd q).val) ?_ ?_
    · intro q
      rw [extPow_c8_val, ZMod.natCast_zmod_val, ofAdd_toAdd]
    · intro q₁ q₂
      rw [← extPow_add]
      have hval : (Multiplicative.toAdd (q₁ * q₂)).val =
          ((Multiplicative.toAdd q₁).val + (Multiplicative.toAdd q₂).val) % 8 := by
        rw [toAdd_mul, ZMod.val_add]
      rw [hval, ← extPow_mod f x hx8]
  · intro w
    let carry : C8 × C8 → ZMod 2 := fun p =>
      if 8 ≤ (Multiplicative.toAdd p.1).val + (Multiplicative.toAdd p.2).val then w else 0
    let c : Z2 (trivAct C8 (ZMod 2)) :=
      ⟨carry, fun g h l => by
        change carry (h, l) - carry (g * h, l) + carry (g, h * l) - carry (g, h) = 0
        have h1 : ∀ u v : C8,
            (if 8 ≤ (Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val then 1 else 0) =
            ((Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val) / 8 := by
          intro u v
          have hu := ZMod.val_lt (Multiplicative.toAdd u)
          have hv := ZMod.val_lt (Multiplicative.toAdd v)
          split_ifs <;> omega
        have hnat :
            ((Multiplicative.toAdd h).val + (Multiplicative.toAdd l).val) / 8 +
            ((Multiplicative.toAdd g).val + (Multiplicative.toAdd (h * l)).val) / 8 =
            ((Multiplicative.toAdd (g * h)).val + (Multiplicative.toAdd l).val) / 8 +
            ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) / 8 := by
          have hg := ZMod.val_lt (Multiplicative.toAdd g)
          have hh := ZMod.val_lt (Multiplicative.toAdd h)
          have hl := ZMod.val_lt (Multiplicative.toAdd l)
          have hgh : (Multiplicative.toAdd (g * h)).val =
              ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) % 8 := by
            rw [toAdd_mul, ZMod.val_add]
          have hhl : (Multiplicative.toAdd (h * l)).val =
              ((Multiplicative.toAdd h).val + (Multiplicative.toAdd l).val) % 8 := by
            rw [toAdd_mul, ZMod.val_add]
          rw [hgh, hhl]
          omega
        have hcast : ∀ u v : C8, carry (u, v) =
            w * ((((Multiplicative.toAdd u).val + (Multiplicative.toAdd v).val) / 8 : ℕ) : ZMod 2) := by
          intro u v
          dsimp only [carry]
          rw [← h1 u v]
          split_ifs <;> simp
        rw [hcast, hcast, hcast, hcast]
        have hz : ((((Multiplicative.toAdd h).val + (Multiplicative.toAdd l).val) / 8 : ℕ) : ZMod 2) +
            ((((Multiplicative.toAdd g).val + (Multiplicative.toAdd (h * l)).val) / 8 : ℕ) : ZMod 2) =
            ((((Multiplicative.toAdd (g * h)).val + (Multiplicative.toAdd l).val) / 8 : ℕ) : ZMod 2) +
            ((((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) / 8 : ℕ) : ZMod 2) := by
          rw [← Nat.cast_add, ← Nat.cast_add, hnat]
        linear_combination w * hz⟩
    refine ⟨c, ?_⟩
    change carry (1, 1) + carry (a_k 1, a) + carry (a_k 2, a) + carry (a_k 3, a) +
      carry (a_k 4, a) + carry (a_k 5, a) + carry (a_k 6, a) + carry (a_k 7, a) = w
    dsimp only [carry, a_k, a]
    have h1' : ¬ 8 ≤ (1 : ZMod 8).val + (1 : ZMod 8).val := by decide
    have h2' : ¬ 8 ≤ (2 : ZMod 8).val + (1 : ZMod 8).val := by decide
    have h3' : ¬ 8 ≤ (3 : ZMod 8).val + (1 : ZMod 8).val := by decide
    have h4' : ¬ 8 ≤ (4 : ZMod 8).val + (1 : ZMod 8).val := by decide
    have h5' : ¬ 8 ≤ (5 : ZMod 8).val + (1 : ZMod 8).val := by decide
    have h6' : ¬ 8 ≤ (6 : ZMod 8).val + (1 : ZMod 8).val := by decide
    have h7' : 8 ≤ (7 : ZMod 8).val + (1 : ZMod 8).val := by decide
    simp [h1', h2', h3', h4', h5', h6', h7']

/-! ### Part 2: `M_{16} = C_8 ⋊_5 C_2` over `ZMod 2` -/

private lemma m16_mul_def (x y : M16) :
    (x * y).left = x.left * m16Act x.right y.left ∧
    (x * y).right = x.right * y.right :=
  ⟨rfl, rfl⟩

private def m16A : M16 := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 8))
private def m16B : M16 := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))
private def m16Ak (k : ZMod 8) : M16 := SemidirectProduct.inl (Multiplicative.ofAdd k)

private lemma m16_extPow_A_fst (f : Z2 (trivAct M16 (ZMod 2))) (n : ℕ) :
    (extPow f (m16A, 0) n).1 = m16Ak (n : ZMod 8) := by
  induction n with
  | zero =>
    apply SemidirectProduct.ext <;> rfl
  | succ n ih =>
    simp only [extPow, extMul, ih]
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd (n : ZMod 8) *
        (m16Act 1 (Multiplicative.ofAdd (1 : ZMod 8))) =
        Multiplicative.ofAdd ((n + 1 : ℕ) : ZMod 8)
      rw [map_one, MulAut.one_apply, Nat.cast_succ, ofAdd_add]
    · simp [m16A, m16Ak]

private lemma m16_h2_equiv : Nonempty (H2 (trivAct M16 (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2) := by
  let Φ : Z2 (trivAct M16 (ZMod 2)) →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    { toFun := fun f =>
        (f.1 (m16B, m16B) + f.1 (1, 1),
         f.1 (m16B, m16A) + f.1 (m16Ak 5, m16B) +
           f.1 (m16Ak 1, m16A) + f.1 (m16Ak 2, m16A) +
           f.1 (m16Ak 3, m16A) + f.1 (m16Ak 4, m16A))
      map_add' := fun u v => by
        apply Prod.ext <;>
        · simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
          ring
      map_smul' := fun c v => by
        apply Prod.ext <;>
        · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring }
  refine ⟨h2EquivOfInvariant Φ ?_ ?_ ?_⟩
  · rintro _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker]
    apply Prod.ext
    · change (α m16B - α (m16B * m16B) + α m16B) + (α 1 - α (1 * 1) + α 1) = 0
      have hb2 : m16B * m16B = 1 := by
        apply SemidirectProduct.ext
        · change 1 * m16Act _ 1 = 1; rw [map_one, one_mul]
        · change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
          congr 1
      rw [hb2, mul_one]
      simp only [zmod2_sub_eq_add]
      have s1 := zmod2_add_self (α m16B)
      have s2 := zmod2_add_self (α 1)
      linear_combination s1 + 2 * s2
    · change (α m16A - α (m16B * m16A) + α m16B) +
        (α m16B - α (m16Ak 5 * m16B) + α (m16Ak 5)) +
        (α m16A - α (m16Ak 1 * m16A) + α (m16Ak 1)) +
        (α m16A - α (m16Ak 2 * m16A) + α (m16Ak 2)) +
        (α m16A - α (m16Ak 3 * m16A) + α (m16Ak 3)) +
        (α m16A - α (m16Ak 4 * m16A) + α (m16Ak 4)) = 0
      have hba : m16B * m16A = m16Ak 5 * m16B := by
        apply SemidirectProduct.ext
        · change 1 * m16Act (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 8)) =
            Multiplicative.ofAdd (5 : ZMod 8) * m16Act 1 1
          have hne : (1 : ZMod 2) ≠ 0 := by decide
          simp [m16Act, hne, mul5Aut]
        · simp [m16A, m16B, m16Ak]
      have ha1 : m16Ak 1 = m16A := rfl
      have h12 : m16Ak 1 * m16A = m16Ak 2 := by
        apply SemidirectProduct.ext
        · change Multiplicative.ofAdd (1 : ZMod 8) * m16Act 1 (Multiplicative.ofAdd 1) = _
          rw [m16Act.map_one, MulAut.one_apply, ← ofAdd_add]; rfl
        · simp [m16A, m16Ak]
      have h23 : m16Ak 2 * m16A = m16Ak 3 := by
        apply SemidirectProduct.ext
        · change Multiplicative.ofAdd (2 : ZMod 8) * m16Act 1 (Multiplicative.ofAdd 1) = _
          rw [m16Act.map_one, MulAut.one_apply, ← ofAdd_add]; rfl
        · simp [m16A, m16Ak]
      have h34 : m16Ak 3 * m16A = m16Ak 4 := by
        apply SemidirectProduct.ext
        · change Multiplicative.ofAdd (3 : ZMod 8) * m16Act 1 (Multiplicative.ofAdd 1) = _
          rw [m16Act.map_one, MulAut.one_apply, ← ofAdd_add]; rfl
        · simp [m16A, m16Ak]
      have h45 : m16Ak 4 * m16A = m16Ak 5 := by
        apply SemidirectProduct.ext
        · change Multiplicative.ofAdd (4 : ZMod 8) * m16Act 1 (Multiplicative.ofAdd 1) = _
          rw [m16Act.map_one, MulAut.one_apply, ← ofAdd_add]; rfl
        · simp [m16A, m16Ak]
      rw [hba, h12, h23, h34, h45, ha1]
      simp only [zmod2_sub_eq_add]
      have sA := zmod2_add_self (α m16A)
      have sB := zmod2_add_self (α m16B)
      have sBA := zmod2_add_self (α (m16Ak 5 * m16B))
      have s2 := zmod2_add_self (α (m16Ak 2))
      have s3 := zmod2_add_self (α (m16Ak 3))
      have s4 := zmod2_add_self (α (m16Ak 4))
      have s5 := zmod2_add_self (α (m16Ak 5))
      linear_combination 3 * sA + sB + sBA + s2 + s3 + s4 + s5
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    have hf1 : f.1 (m16B, m16B) + f.1 (1, 1) = 0 := congrArg Prod.fst hf
    have hf2 : f.1 (m16B, m16A) + f.1 (m16Ak 5, m16B) +
        f.1 (m16Ak 1, m16A) + f.1 (m16Ak 2, m16A) +
        f.1 (m16Ak 3, m16A) + f.1 (m16Ak 4, m16A) = 0 := congrArg Prod.snd hf
    let ta : M16 × ZMod 2 := (m16A, 0)
    let tb : M16 × ZMod 2 := (m16B, 0)
    have htb2 : extMul f tb tb = extOne f := by
      apply Prod.ext
      · apply SemidirectProduct.ext
        · change 1 * m16Act _ 1 = 1; rw [map_one, one_mul]
        · change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
          congr 1
      · change 0 + 0 + f.1 (m16B, m16B) = f.1 (1, 1)
        rw [zero_add, zero_add]
        exact zmod2_eq_of_add_eq_zero hf1
    have hrel : extMul f tb ta = extMul f (extPow f ta 5) tb := by
      apply Prod.ext
      · change m16B * m16A = (extPow f ta 5).1 * m16B
        rw [m16_extPow_A_fst]
        apply SemidirectProduct.ext
        · change 1 * m16Act (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 8)) =
            Multiplicative.ofAdd (5 : ZMod 8) * m16Act 1 1
          simp [m16Act, mul5Aut]
        · simp [m16A, m16B, m16Ak]
      · have hp5 : (extPow f ta 5).2 =
            f.1 (m16Ak 1, m16A) + f.1 (m16Ak 2, m16A) +
            f.1 (m16Ak 3, m16A) + f.1 (m16Ak 4, m16A) := by
          have hm : ∀ k : ℕ, (extPow f ta k).1 = m16Ak (k : ZMod 8) := m16_extPow_A_fst f
          have hstep : ∀ k : ℕ, (extPow f ta (k + 1)).2 = (extPow f ta k).2 + f.1 (m16Ak (k : ZMod 8), m16A) := by
            intro k
            change (extPow f ta k).2 + 0 + f.1 ((extPow f ta k).1, m16A) = _
            rw [add_zero, hm k]
          rw [hstep 4, hstep 3, hstep 2, hstep 1, hstep 0]
          have h0 : (extPow f ta 0).2 = f.1 (1, 1) := rfl
          have hm0 : m16Ak ((0 : ℕ) : ZMod 8) = 1 := by apply SemidirectProduct.ext <;> rfl
          rw [h0, hm0, cocycle2_one_left f m16A, zmod2_add_self, zero_add]
          simp only [Nat.cast_one, Nat.cast_ofNat]
        change 0 + 0 + f.1 (m16B, m16A) = (extPow f ta 5).2 + 0 + f.1 ((extPow f ta 5).1, m16B)
        rw [m16_extPow_A_fst, hp5, zero_add, zero_add, add_zero]
        exact zmod2_eq_of_add_eq_zero (by linear_combination hf2)
    -- By induction: tb * ta^k = ta^(5k) * tb
    have hcomm : ∀ k : ℕ, extMul f tb (extPow f ta k) = extMul f (extPow f ta (5 * k)) tb := by
      intro k; induction k with
      | zero =>
        simp only [extPow, extMul_one_right, extMul_one_left]
      | succ k ih =>
        rw [extPow, ← extMul_assoc, ih, extMul_assoc, hrel, ← extMul_assoc, ← extPow_add]
        have : 5 * k + 5 = 5 * (k + 1) := by ring
        rw [this]
    -- Deduce ta^25 = ta!
    have hta25 : extPow f ta 25 = ta := by
      calc extPow f ta 25 = extMul f (extPow f ta 25) (extOne f) := (extMul_one_right f _).symm
        _ = extMul f (extPow f ta 25) (extMul f tb tb) := by rw [htb2]
        _ = extMul f (extMul f (extPow f ta (5 * 5)) tb) tb := by rw [← extMul_assoc]
        _ = extMul f (extMul f tb (extPow f ta 5)) tb := by rw [← hcomm 5]
        _ = extMul f tb (extMul f (extPow f ta 5) tb) := extMul_assoc f _ _ _
        _ = extMul f tb (extMul f tb ta) := by rw [← hrel]
        _ = extMul f (extMul f tb tb) ta := (extMul_assoc f _ _ _).symm
        _ = extMul f (extOne f) ta := by rw [htb2]
        _ = ta := extMul_one_left f ta
    -- Show ta^8 = extOne f!
    have hta8_fst : (extPow f ta 8).1 = 1 := by
      rw [m16_extPow_A_fst]; apply SemidirectProduct.ext <;> rfl
    have hta16 : extPow f ta 16 = extOne f := by
      rw [show (16 : ℕ) = 8 + 8 from rfl, extPow_add]
      apply Prod.ext
      · simp [extMul, hta8_fst, extOne]
      · change (extPow f ta 8).2 + (extPow f ta 8).2 + f.1 ((extPow f ta 8).1, (extPow f ta 8).1) =
          f.1 (1, 1)
        rw [hta8_fst, zmod2_add_self, zero_add]
    have hta8 : extPow f ta 8 = extOne f := by
      have h25 : extPow f ta 25 = extMul f (extPow f ta 8) ta := by
        rw [show (25 : ℕ) = 16 + 8 + 1 from rfl, extPow_add, extPow_add, hta16, extMul_one_left,
          extPow_one]
      rw [h25] at hta25
      have hsnd := congrArg Prod.snd hta25
      change (extPow f ta 8).2 + 0 + f.1 ((extPow f ta 8).1, m16A) = 0 at hsnd
      rw [hta8_fst, cocycle2_one_left, add_zero] at hsnd
      apply Prod.ext
      · exact hta8_fst
      · exact zmod2_eq_of_add_eq_zero hsnd
    -- Construct section ψ(i, j) = ta^(i.val) * tb^(j.val)
    let ψ : M16 → M16 × ZMod 2 := fun g =>
      extMul f (extPow f ta (Multiplicative.toAdd g.left).val)
               (extPow f tb (Multiplicative.toAdd g.right).val)
    refine mem_range_d1_of_section f ψ ?_ ?_
    · intro g
      change (extPow f ta (Multiplicative.toAdd g.left).val).1 *
        (extPow f tb (Multiplicative.toAdd g.right).val).1 = g
      rw [m16_extPow_A_fst]
      have hcases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      rcases hcases (Multiplicative.toAdd g.right) with hr | hr
      · have hrv : (Multiplicative.toAdd g.right).val = 0 := by rw [hr]; rfl
        rw [hrv, extPow, extOne, mul_one]
        apply SemidirectProduct.ext
        · change Multiplicative.ofAdd ((Multiplicative.toAdd g.left).val : ZMod 8) = g.left
          rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
        · change 1 = g.right
          exact (by simpa using congrArg Multiplicative.ofAdd hr.symm)
      · have hrv : (Multiplicative.toAdd g.right).val = 1 := by rw [hr]; rfl
        rw [hrv, extPow_one]
        apply SemidirectProduct.ext
        · change Multiplicative.ofAdd ((Multiplicative.toAdd g.left).val : ZMod 8) *
            m16Act 1 1 = g.left
          rw [m16Act.map_one, MulAut.one_apply, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
        · change 1 * Multiplicative.ofAdd (1 : ZMod 2) = g.right
          rw [one_mul]
          exact (by simpa using congrArg Multiplicative.ofAdd hr.symm)
    · intro g h
      dsimp only [ψ]
      have hcases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      have htb_pow2 : extPow f tb 2 = extOne f := by
        simpa [extPow, extMul_one_left] using htb2
      rcases hcases (Multiplicative.toAdd g.right) with hr | hr
      · have hrv : (Multiplicative.toAdd g.right).val = 0 := by rw [hr]; rfl
        have hgr : g.right = 1 := by simpa using congrArg Multiplicative.ofAdd hr
        have hleft : (Multiplicative.toAdd (g * h).left).val =
            ((Multiplicative.toAdd g.left).val + (Multiplicative.toAdd h.left).val) % 8 := by
          change (Multiplicative.toAdd (g.left * m16Act g.right h.left)).val = _
          rw [hgr, map_one, MulAut.one_apply, toAdd_mul, ZMod.val_add]
        have hright : (Multiplicative.toAdd (g * h).right).val =
            (Multiplicative.toAdd h.right).val := by
          change (Multiplicative.toAdd (g.right * h.right)).val = _
          rw [hgr, one_mul]
        rw [hrv, hleft, hright, extPow, extMul_one_right, ← extPow_mod f ta hta8,
          extPow_add, extMul_assoc]
      · have hrv : (Multiplicative.toAdd g.right).val = 1 := by rw [hr]; rfl
        have hgr : g.right = Multiplicative.ofAdd (1 : ZMod 2) := by
          simpa using congrArg Multiplicative.ofAdd hr
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        have hleft : (Multiplicative.toAdd (g * h).left).val =
            ((Multiplicative.toAdd g.left).val + 5 * (Multiplicative.toAdd h.left).val) % 8 := by
          change (Multiplicative.toAdd (g.left * m16Act g.right h.left)).val = _
          rw [hgr]
          simp only [m16Act, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
            hne, ↓reduceIte, mul5Aut, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_mul,
            ZMod.val_add, ZMod.val_mul]
          have h5 : (5 : ZMod 8).val = 5 := by decide
          rw [h5, Nat.add_mod_mod]
        have hright : (Multiplicative.toAdd (g * h).right).val =
            (1 + (Multiplicative.toAdd h.right).val) % 2 := by
          change (Multiplicative.toAdd (g.right * h.right)).val = _
          rw [hgr, toAdd_mul, toAdd_ofAdd, ZMod.val_add]
          rfl
        rw [hrv, hleft, hright, extPow_one, ← extPow_mod f ta hta8, ← extPow_mod f tb htb_pow2]
        calc extMul f (extPow f ta ((Multiplicative.toAdd g.left).val + 5 * (Multiplicative.toAdd h.left).val))
                      (extPow f tb (1 + (Multiplicative.toAdd h.right).val))
            = extMul f (extMul f (extPow f ta (Multiplicative.toAdd g.left).val)
                                 (extPow f ta (5 * (Multiplicative.toAdd h.left).val)))
                       (extMul f tb (extPow f tb (Multiplicative.toAdd h.right).val)) := by
                rw [extPow_add, extPow_add, extPow_one]
          _ = extMul f (extPow f ta (Multiplicative.toAdd g.left).val)
                (extMul f (extMul f (extPow f ta (5 * (Multiplicative.toAdd h.left).val)) tb)
                          (extPow f tb (Multiplicative.toAdd h.right).val)) := by
                simp only [extMul_assoc]
          _ = extMul f (extPow f ta (Multiplicative.toAdd g.left).val)
                (extMul f (extMul f tb (extPow f ta (Multiplicative.toAdd h.left).val))
                          (extPow f tb (Multiplicative.toAdd h.right).val)) := by
                rw [← hcomm]
          _ = extMul f (extMul f (extPow f ta (Multiplicative.toAdd g.left).val) tb)
                       (extMul f (extPow f ta (Multiplicative.toAdd h.left).val)
                                 (extPow f tb (Multiplicative.toAdd h.right).val)) := by
                simp only [extMul_assoc]
  · intro ⟨u, v⟩
    let c1 : M16 × M16 → ZMod 2 := fun p =>
      Multiplicative.toAdd p.1.right * Multiplicative.toAdd p.2.right
    let c2 : M16 × M16 → ZMod 2 := fun p =>
      Multiplicative.toAdd p.1.right *
        ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd p.2.left)
    have hmul_left_mod2 : ∀ x y : M16,
        ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd (x * y).left) =
        ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd x.left) +
        ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (Multiplicative.toAdd y.left) := by
      intro x y
      change ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
        (Multiplicative.toAdd (x.left * m16Act x.right y.left)) = _
      rw [toAdd_mul, map_add]
      congr 1
      have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hcases (Multiplicative.toAdd x.right) with hx | hx
      · simp only [m16Act, MonoidHom.coe_mk, OneHom.coe_mk, hx, ↓reduceIte, MulAut.one_apply]
      · simp only [m16Act, MonoidHom.coe_mk, OneHom.coe_mk, hx,
          show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul5Aut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          toAdd_ofAdd, map_mul]
        have h5 : ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (5 : ZMod 8) = 1 := by
          rw [show (5 : ZMod 8) = ((5 : ℕ) : ZMod 8) from rfl, map_natCast]; decide
        rw [h5, one_mul]
    let c : Z2 (trivAct M16 (ZMod 2)) :=
      ⟨fun p => u * c1 p + v * c2 p, fun g h l => by
        change (u * c1 (h, l) + v * c2 (h, l)) - (u * c1 (g * h, l) + v * c2 (g * h, l)) +
          (u * c1 (g, h * l) + v * c2 (g, h * l)) - (u * c1 (g, h) + v * c2 (g, h)) = 0
        dsimp only [c1, c2]
        have hr1 : Multiplicative.toAdd (g * h).right =
            Multiplicative.toAdd g.right + Multiplicative.toAdd h.right := toAdd_mul _ _
        have hr2 : Multiplicative.toAdd (h * l).right =
            Multiplicative.toAdd h.right + Multiplicative.toAdd l.right := toAdd_mul _ _
        rw [hr1, hr2, hmul_left_mod2 h l]
        ring⟩
    refine ⟨c, ?_⟩
    have hbL : m16B.left = 1 := rfl
    have hbR : m16B.right = Multiplicative.ofAdd (1 : ZMod 2) := rfl
    have haL : m16A.left = Multiplicative.ofAdd (1 : ZMod 8) := rfl
    have haR : m16A.right = 1 := rfl
    have hakL : ∀ k : ZMod 8, (m16Ak k).left = Multiplicative.ofAdd k := fun _ => rfl
    have hakR : ∀ k : ZMod 8, (m16Ak k).right = 1 := fun _ => rfl
    apply Prod.ext
    · change (u * c1 (m16B, m16B) + v * c2 (m16B, m16B)) +
        (u * c1 (1, 1) + v * c2 (1, 1)) = u
      dsimp only [c1, c2]
      rw [hbL, hbR, SemidirectProduct.one_left, SemidirectProduct.one_right]
      simp only [toAdd_one, toAdd_ofAdd, map_zero]
      ring
    · change (u * c1 (m16B, m16A) + v * c2 (m16B, m16A)) +
        (u * c1 (m16Ak 5, m16B) + v * c2 (m16Ak 5, m16B)) +
        (u * c1 (m16Ak 1, m16A) + v * c2 (m16Ak 1, m16A)) +
        (u * c1 (m16Ak 2, m16A) + v * c2 (m16Ak 2, m16A)) +
        (u * c1 (m16Ak 3, m16A) + v * c2 (m16Ak 3, m16A)) +
        (u * c1 (m16Ak 4, m16A) + v * c2 (m16Ak 4, m16A)) = v
      dsimp only [c1, c2]
      rw [hbR, haL, haR, hakR 5, hakR 1, hakR 2, hakR 3, hakR 4]
      simp only [toAdd_one, toAdd_ofAdd, map_one]
      ring

/-! ### Part 3: `V_4` and `D_8 = V_4 ⋊_{swap} C_2` over `ZMod 2` -/

private def v4X : V4 := (Multiplicative.ofAdd (1 : ZMod 2), 1)
private def v4Y : V4 := (1, Multiplicative.ofAdd (1 : ZMod 2))

private noncomputable def h1V4Equiv : H1 (trivAct V4 (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 := by
  let Φ : Z1 (trivAct V4 (ZMod 2)) →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    { toFun := fun f => (f.1 v4X, f.1 v4Y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.range (d0 (trivAct V4 (ZMod 2)))) Φ
    (by rw [d0_triv_eq_zero, LinearMap.range_zero]; exact bot_le)) ⟨?_, ?_⟩
  · intro x y
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    refine Submodule.Quotient.induction_on _ y fun g => ?_
    intro h
    rw [Submodule.Quotient.eq, d0_triv_eq_zero, LinearMap.range_zero, Submodule.mem_bot]
    set k := f - g
    have hf : Φ k = 0 := by rw [map_sub, sub_eq_zero]; exact h
    have hx : k.1 v4X = 0 := congrArg Prod.fst hf
    have hy : k.1 v4Y = 0 := congrArg Prod.snd hf
    have h1 : k.1 1 = 0 := by
      have := k.2 1 1
      change k.1 (1 * 1) = k.1 1 + k.1 1 at this
      rw [mul_one, zmod2_add_self] at this; exact this
    apply Subtype.ext; funext ⟨a, b⟩
    rcases zmod2_cases (Multiplicative.toAdd a) with ha | ha <;>
    rcases zmod2_cases (Multiplicative.toAdd b) with hb | hb
    · have ha' : a = 1 := by simpa using congrArg Multiplicative.ofAdd ha
      have hb' : b = 1 := by simpa using congrArg Multiplicative.ofAdd hb
      subst ha'; subst hb'; exact h1
    · have ha' : a = 1 := by simpa using congrArg Multiplicative.ofAdd ha
      have hb' : b = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd hb
      subst ha'; subst hb'; exact hy
    · have ha' : a = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd ha
      have hb' : b = 1 := by simpa using congrArg Multiplicative.ofAdd hb
      subst ha'; subst hb'; exact hx
    · have ha' : a = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd ha
      have hb' : b = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd hb
      subst ha'; subst hb'
      have hxy' : (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) = v4X * v4Y := by
        apply Prod.ext <;> simp [v4X, v4Y]
      rw [hxy']
      have := k.2 v4X v4Y
      change k.1 (v4X * v4Y) = k.1 v4Y + k.1 v4X at this
      rw [this, hx, hy, add_zero]; rfl
  · intro ⟨u, v⟩
    let c : Z1 (trivAct V4 (ZMod 2)) :=
      ⟨fun p => u * Multiplicative.toAdd p.1 + v * Multiplicative.toAdd p.2, fun g h => by
        change u * Multiplicative.toAdd (g.1 * h.1) + v * Multiplicative.toAdd (g.2 * h.2) =
          (u * Multiplicative.toAdd h.1 + v * Multiplicative.toAdd h.2) +
          (u * Multiplicative.toAdd g.1 + v * Multiplicative.toAdd g.2)
        rw [toAdd_mul, toAdd_mul]; ring⟩
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    apply Prod.ext <;> simp [Φ, c, v4X, v4Y]

private noncomputable def h2V4Phi :
    Z2 (trivAct V4 (ZMod 2)) →ₗ[ZMod 2] ZMod 2 × ZMod 2 × ZMod 2 where
  toFun f := (f.1 (v4X, v4X) + f.1 (1, 1), f.1 (v4Y, v4Y) + f.1 (1, 1),
    f.1 (v4X, v4Y) + f.1 (v4Y, v4X))
  map_add' u v := by
    apply Prod.ext
    · simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add]; ring
    · apply Prod.ext
      · simp only [Submodule.coe_add, Pi.add_apply, Prod.snd_add, Prod.fst_add]; ring
      · simp only [Submodule.coe_add, Pi.add_apply, Prod.snd_add]; ring
  map_smul' c v := by
    apply Prod.ext
    · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst]; ring
    · apply Prod.ext
      · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Prod.smul_snd, Prod.smul_fst]; ring
      · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]; ring

private noncomputable def h2V4Equiv :
    H2 (trivAct V4 (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 × ZMod 2 := by
  refine h2EquivOfInvariant h2V4Phi ?_ ?_ ?_
  · rintro _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker]
    have hx2 : v4X * v4X = 1 := by
      apply Prod.ext
      · change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; congr 1
      · simp [v4X]
    have hy2 : v4Y * v4Y = 1 := by
      apply Prod.ext
      · simp [v4Y]
      · change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; congr 1
    have hcomm : v4X * v4Y = v4Y * v4X := by apply Prod.ext <;> simp [v4X, v4Y]
    apply Prod.ext
    · change (α v4X - α (v4X * v4X) + α v4X) + (α 1 - α (1 * 1) + α 1) = 0
      rw [hx2, mul_one]; simp only [zmod2_sub_eq_add]
      linear_combination zmod2_add_self (α v4X) + 2 * zmod2_add_self (α 1)
    · apply Prod.ext
      · change (α v4Y - α (v4Y * v4Y) + α v4Y) + (α 1 - α (1 * 1) + α 1) = 0
        rw [hy2, mul_one]; simp only [zmod2_sub_eq_add]
        linear_combination zmod2_add_self (α v4Y) + 2 * zmod2_add_self (α 1)
      · change (α v4Y - α (v4X * v4Y) + α v4X) + (α v4X - α (v4Y * v4X) + α v4Y) = 0
        rw [hcomm]; simp only [zmod2_sub_eq_add]
        linear_combination zmod2_add_self (α v4X) + zmod2_add_self (α v4Y) +
          zmod2_add_self (α (v4Y * v4X))
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    have hf1 : f.1 (v4X, v4X) + f.1 (1, 1) = 0 := congrArg Prod.fst hf
    have hf2 : f.1 (v4Y, v4Y) + f.1 (1, 1) = 0 := congrArg (fun p => p.2.1) hf
    have hf3 : f.1 (v4X, v4Y) + f.1 (v4Y, v4X) = 0 := congrArg (fun p => p.2.2) hf
    let tx : V4 × ZMod 2 := (v4X, 0)
    let ty : V4 × ZMod 2 := (v4Y, 0)
    have htx2 : extPow f tx 2 = extOne f := by
      apply Prod.ext
      · apply Prod.ext
        · change 1 * Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
          rw [one_mul]; change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; congr 1
        · change (1 : Multiplicative (ZMod 2)) * 1 * 1 = 1; simp
      · change f.1 (1, 1) + 0 + f.1 (1, v4X) + 0 + f.1 (1 * v4X, v4X) = f.1 (1, 1)
        rw [one_mul, cocycle2_one_left f v4X, add_zero, add_zero, zmod2_add_self, zero_add]
        exact zmod2_eq_of_add_eq_zero hf1
    have hty2 : extPow f ty 2 = extOne f := by
      apply Prod.ext
      · apply Prod.ext
        · change (1 : Multiplicative (ZMod 2)) * 1 * 1 = 1; simp
        · change 1 * Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
          rw [one_mul]; change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; congr 1
      · change f.1 (1, 1) + 0 + f.1 (1, v4Y) + 0 + f.1 (1 * v4Y, v4Y) = f.1 (1, 1)
        rw [one_mul, cocycle2_one_left f v4Y, add_zero, add_zero, zmod2_add_self, zero_add]
        exact zmod2_eq_of_add_eq_zero hf2
    have hxy : extMul f tx ty = extMul f ty tx := by
      apply Prod.ext
      · apply Prod.ext
        · change Multiplicative.ofAdd (1 : ZMod 2) * 1 = 1 * Multiplicative.ofAdd 1; simp
        · change (1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 1 * 1; simp
      · change 0 + 0 + f.1 (v4X, v4Y) = 0 + 0 + f.1 (v4Y, v4X)
        simp only [zero_add]
        exact zmod2_eq_of_add_eq_zero hf3
    have hcomm_pow : ∀ m n : ℕ,
        extMul f (extPow f ty m) (extPow f tx n) = extMul f (extPow f tx n) (extPow f ty m) := by
      intro m n
      induction m with
      | zero => simp [extPow, extMul_one_left, extMul_one_right]
      | succ m ihm =>
        have hstep : ∀ k, extMul f ty (extPow f tx k) = extMul f (extPow f tx k) ty := by
          intro k; induction k with
          | zero => simp [extPow, extMul_one_left, extMul_one_right]
          | succ k ihk =>
            rw [extPow, ← extMul_assoc, ihk, extMul_assoc, ← hxy, ← extMul_assoc]
        rw [extPow, extMul_assoc, hstep, ← extMul_assoc, ihm, extMul_assoc]
    let ψ : V4 → V4 × ZMod 2 := fun g =>
      extMul f (extPow f tx (Multiplicative.toAdd g.1).val)
               (extPow f ty (Multiplicative.toAdd g.2).val)
    refine mem_range_d1_of_section f ψ ?_ ?_
    · intro ⟨a, b⟩
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hv0 : (0 : ZMod 2).val = 0 := rfl
      rcases zmod2_cases (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_cases (Multiplicative.toAdd b) with hb | hb
      · have ha' : a = 1 := by simpa using congrArg Multiplicative.ofAdd ha
        have hb' : b = 1 := by simpa using congrArg Multiplicative.ofAdd hb
        subst ha'; subst hb'; rfl
      · have ha' : a = 1 := by simpa using congrArg Multiplicative.ofAdd ha
        have hb' : b = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd hb
        subst ha'; subst hb'
        simp only [ψ, toAdd_one, toAdd_ofAdd, hv0, hv1, extPow, extPow_one, extMul, extOne, ty, v4Y, one_mul]
      · have ha' : a = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd ha
        have hb' : b = 1 := by simpa using congrArg Multiplicative.ofAdd hb
        subst ha'; subst hb'
        simp only [ψ, toAdd_one, toAdd_ofAdd, hv0, hv1, extPow, extPow_one, extMul, extOne, tx, v4X, mul_one]
      · have ha' : a = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd ha
        have hb' : b = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd hb
        subst ha'; subst hb'
        simp only [ψ, toAdd_ofAdd, hv1, extPow_one, extMul, tx, ty, v4X, v4Y]
        apply Prod.ext <;> simp
    · intro g h
      dsimp only [ψ]
      have h1 : (Multiplicative.toAdd (g * h).1).val =
          ((Multiplicative.toAdd g.1).val + (Multiplicative.toAdd h.1).val) % 2 := by
        change (Multiplicative.toAdd (g.1 * h.1)).val = _; rw [toAdd_mul, ZMod.val_add]
      have h2 : (Multiplicative.toAdd (g * h).2).val =
          ((Multiplicative.toAdd g.2).val + (Multiplicative.toAdd h.2).val) % 2 := by
        change (Multiplicative.toAdd (g.2 * h.2)).val = _; rw [toAdd_mul, ZMod.val_add]
      rw [h1, h2, ← extPow_mod f tx htx2, ← extPow_mod f ty hty2]
      calc extMul f (extPow f tx ((Multiplicative.toAdd g.1).val + (Multiplicative.toAdd h.1).val))
                    (extPow f ty ((Multiplicative.toAdd g.2).val + (Multiplicative.toAdd h.2).val))
          = extMul f (extMul f (extPow f tx (Multiplicative.toAdd g.1).val)
                               (extPow f tx (Multiplicative.toAdd h.1).val))
                     (extMul f (extPow f ty (Multiplicative.toAdd g.2).val)
                               (extPow f ty (Multiplicative.toAdd h.2).val)) := by
              rw [extPow_add, extPow_add]
        _ = extMul f (extPow f tx (Multiplicative.toAdd g.1).val)
              (extMul f (extMul f (extPow f tx (Multiplicative.toAdd h.1).val)
                                  (extPow f ty (Multiplicative.toAdd g.2).val))
                        (extPow f ty (Multiplicative.toAdd h.2).val)) := by
              simp only [extMul_assoc]
        _ = extMul f (extPow f tx (Multiplicative.toAdd g.1).val)
              (extMul f (extMul f (extPow f ty (Multiplicative.toAdd g.2).val)
                                  (extPow f tx (Multiplicative.toAdd h.1).val))
                        (extPow f ty (Multiplicative.toAdd h.2).val)) := by
              rw [← hcomm_pow]
        _ = extMul f (extMul f (extPow f tx (Multiplicative.toAdd g.1).val)
                               (extPow f ty (Multiplicative.toAdd g.2).val))
                     (extMul f (extPow f tx (Multiplicative.toAdd h.1).val)
                               (extPow f ty (Multiplicative.toAdd h.2).val)) := by
              simp only [extMul_assoc]
  · intro ⟨u, v, w⟩
    let c : Z2 (trivAct V4 (ZMod 2)) :=
      ⟨fun p => u * (Multiplicative.toAdd p.1.1 * Multiplicative.toAdd p.2.1) +
                v * (Multiplicative.toAdd p.1.2 * Multiplicative.toAdd p.2.2) +
                w * (Multiplicative.toAdd p.1.1 * Multiplicative.toAdd p.2.2),
       fun g h l => by
        dsimp only [trivAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.id_apply]
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul]
        ring⟩
    refine ⟨c, ?_⟩
    apply Prod.ext
    · change (u * (1 * 1) + v * (0 * 0) + w * (1 * 0)) +
        (u * (0 * 0) + v * (0 * 0) + w * (0 * 0)) = u; ring
    · apply Prod.ext
      · change (u * (0 * 0) + v * (1 * 1) + w * (0 * 1)) +
          (u * (0 * 0) + v * (0 * 0) + w * (0 * 0)) = v; ring
      · change (u * (1 * 0) + v * (0 * 1) + w * (1 * 1)) +
          (u * (0 * 1) + v * (1 * 0) + w * (0 * 0)) = w; ring

private def d8X : D8 := SemidirectProduct.inl v4X
private def d8Y : D8 := SemidirectProduct.inl v4Y
private def d8S : D8 := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))
private def d8T : D8 := d8X * d8S

private def d8K (a b : ZMod 2) : ZMod 4 :=
  if a = 0 then (if b = 0 then 0 else 3) else (if b = 0 then 1 else 2)

private def d8ToKR (g : D8) : ZMod 4 × ZMod 2 :=
  let a := Multiplicative.toAdd g.left.1
  let b := Multiplicative.toAdd g.left.2
  let s := Multiplicative.toAdd g.right
  (d8K a b, s + a + b)

private def d8FromKR (p : ZMod 4 × ZMod 2) : D8 :=
  let a : ZMod 2 := if p.1 = 1 ∨ p.1 = 2 then 1 else 0
  let b : ZMod 2 := if p.1 = 2 ∨ p.1 = 3 then 1 else 0
  let s : ZMod 2 := p.2 + a + b
  ⟨(Multiplicative.ofAdd a, Multiplicative.ofAdd b), Multiplicative.ofAdd s⟩

private lemma d8_fromKR_toKR (g : D8) : d8FromKR (d8ToKR g) = g := by
  rcases g with ⟨⟨a, b⟩, s⟩
  have ea : a = Multiplicative.ofAdd (Multiplicative.toAdd a) := (ofAdd_toAdd a).symm
  have eb : b = Multiplicative.ofAdd (Multiplicative.toAdd b) := (ofAdd_toAdd b).symm
  have es : s = Multiplicative.ofAdd (Multiplicative.toAdd s) := (ofAdd_toAdd s).symm
  rcases zmod2_cases (Multiplicative.toAdd a) with ha | ha <;>
  rcases zmod2_cases (Multiplicative.toAdd b) with hb | hb <;>
  rcases zmod2_cases (Multiplicative.toAdd s) with hs | hs <;>
  · rw [ha] at ea; rw [hb] at eb; rw [hs] at es
    subst ea; subst eb; subst es
    apply SemidirectProduct.ext
    · apply Prod.ext <;>
      · apply Multiplicative.toAdd.injective
        simp only [d8FromKR, d8ToKR, d8K, toAdd_ofAdd]
        decide
    · apply Multiplicative.toAdd.injective
      simp only [d8FromKR, d8ToKR, d8K, toAdd_ofAdd]
      decide

private lemma d8_toKR_inj {g₁ g₂ : D8} (h : d8ToKR g₁ = d8ToKR g₂) : g₁ = g₂ := by
  have := congrArg d8FromKR h
  rwa [d8_fromKR_toKR, d8_fromKR_toKR] at this

private def d8C3 (p : D8 × D8) : ZMod 2 :=
  let (k1, r1) := d8ToKR p.1
  let (k2, _) := d8ToKR p.2
  let v : ℕ := (k1.val + if r1 = 0 then k2.val else (8 - k2.val) % 8) % 8
  if 4 ≤ v then 1 else 0

private lemma d8K_mul_eq (a1 b1 s1 a2 b2 : ZMod 2) :
    d8K (a1 + if s1 = 0 then a2 else b2) (b1 + if s1 = 0 then b2 else a2) =
    d8K a1 b1 + if s1 + a1 + b1 = 0 then d8K a2 b2 else -d8K a2 b2 := by
  fin_cases a1 <;> fin_cases b1 <;> fin_cases s1 <;> fin_cases a2 <;> fin_cases b2 <;> decide

private lemma d8_mul_toKR (g h : D8) :
    d8ToKR (g * h) =
      ((d8ToKR g).1 + (if (d8ToKR g).2 = 0 then (d8ToKR h).1 else -(d8ToKR h).1),
       (d8ToKR g).2 + (d8ToKR h).2) := by
  dsimp only [d8ToKR]
  have hact : ∀ s : C2, ∀ v : V4,
      Multiplicative.toAdd (d8Act s v).1 =
        (if Multiplicative.toAdd s = 0 then Multiplicative.toAdd v.1 else Multiplicative.toAdd v.2) ∧
      Multiplicative.toAdd (d8Act s v).2 =
        (if Multiplicative.toAdd s = 0 then Multiplicative.toAdd v.2 else Multiplicative.toAdd v.1) := by
    intro s v
    rcases zmod2_cases (Multiplicative.toAdd s) with hs | hs
    · simp only [d8Act, MonoidHom.coe_mk, OneHom.coe_mk, hs, ↓reduceIte, MulAut.one_apply, and_self]
    · simp only [d8Act, MonoidHom.coe_mk, OneHom.coe_mk, hs, zmod2_one_ne_zero, ↓reduceIte,
        swapAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, and_self]
  apply Prod.ext
  · change d8K (Multiplicative.toAdd (g.left.1 * (d8Act g.right h.left).1))
               (Multiplicative.toAdd (g.left.2 * (d8Act g.right h.left).2)) = _
    rw [toAdd_mul, toAdd_mul, (hact g.right h.left).1, (hact g.right h.left).2]
    exact d8K_mul_eq _ _ _ _ _
  · change Multiplicative.toAdd (g.right * h.right) +
      Multiplicative.toAdd (g.left.1 * (d8Act g.right h.left).1) +
      Multiplicative.toAdd (g.left.2 * (d8Act g.right h.left).2) = _
    rw [toAdd_mul, toAdd_mul, toAdd_mul, (hact g.right h.left).1, (hact g.right h.left).2]
    rcases zmod2_cases (Multiplicative.toAdd g.right) with hs | hs <;> simp [hs] <;> ring

private lemma d8_toKR_one : d8ToKR 1 = (0, 0) := by
  simp only [d8ToKR, d8K]; decide

private lemma d8_toKR_S : d8ToKR d8S = (0, 1) := by
  simp only [d8ToKR, d8K, d8S, SemidirectProduct.inr, MonoidHom.coe_mk, OneHom.coe_mk,
    Prod.fst_one, Prod.snd_one, toAdd_one, toAdd_ofAdd]; decide

private lemma d8_toKR_X : d8ToKR d8X = (1, 1) := by
  simp only [d8ToKR, d8K, d8X, v4X, SemidirectProduct.inl, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_one, toAdd_ofAdd]; decide

private lemma d8_toKR_Y : d8ToKR d8Y = (3, 1) := by
  simp only [d8ToKR, d8K, d8Y, v4Y, SemidirectProduct.inl, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_one, toAdd_ofAdd]; decide

private lemma d8_toKR_T : d8ToKR d8T = (1, 0) := by
  change d8ToKR (d8X * d8S) = (1, 0)
  rw [d8_mul_toKR, d8_toKR_X, d8_toKR_S]
  decide

private lemma d8C3_step_aux (k1 : ZMod 4) (r1 : ZMod 2) (k2 : ZMod 4) :
    (k1.val : ZMod 8) + (if r1 = 0 then (k2.val : ZMod 8) else -(k2.val : ZMod 8)) =
    ((k1 + if r1 = 0 then k2 else -k2).val : ZMod 8) +
    (if (if 4 ≤ (k1.val + if r1 = 0 then k2.val else (8 - k2.val) % 8) % 8
        then (1 : ZMod 2) else 0) = 1 then (4 : ZMod 8) else 0) := by
  fin_cases k1 <;> fin_cases r1 <;> fin_cases k2 <;> decide

private lemma d8C3_is_cocycle (g h l : D8) :
    d8C3 (h, l) - d8C3 (g * h, l) + d8C3 (g, h * l) - d8C3 (g, h) = 0 := by
  -- Use explicit D16 = ZMod 8 x ZMod 2 carry identity!
  let lift : ZMod 4 × ZMod 2 → ZMod 8 × ZMod 2 := fun p => ((p.1.val : ZMod 8), p.2)
  let d16Mul : (ZMod 8 × ZMod 2) → (ZMod 8 × ZMod 2) → (ZMod 8 × ZMod 2) := fun x y =>
    (x.1 + (if x.2 = 0 then y.1 else -y.1), x.2 + y.2)
  have h16_assoc : ∀ x y z : ZMod 8 × ZMod 2,
      d16Mul (d16Mul x y) z = d16Mul x (d16Mul y z) := by
    rintro ⟨a1, r1⟩ ⟨a2, r2⟩ ⟨a3, r3⟩
    have hcases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    rcases hcases r1 with hr1 | hr1 <;> rcases hcases r2 with hr2 | hr2
    · subst hr1; subst hr2; apply Prod.ext <;> simp [d16Mul]; ring
    · subst hr1; subst hr2; apply Prod.ext <;> simp [d16Mul]; ring
    · subst hr1; subst hr2; apply Prod.ext <;> simp [d16Mul]; ring
    · subst hr1; subst hr2
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      apply Prod.ext
      · simp [d16Mul, h11, h10]; ring
      · simp [d16Mul, h11]; rw [← add_assoc, h11, zero_add]
  have hstep : ∀ x y : D8,
      (d16Mul (lift (d8ToKR x)) (lift (d8ToKR y))).1 =
        (lift (d8ToKR (x * y))).1 + (if d8C3 (x, y) = 1 then (4 : ZMod 8) else 0) := by
    intro x y
    have hmul := d8_mul_toKR x y
    dsimp only [d8C3, lift, d16Mul]
    rw [hmul]
    exact d8C3_step_aux (d8ToKR x).1 (d8ToKR x).2 (d8ToKR y).1
  have hstep_snd : ∀ x y : D8,
      (d16Mul (lift (d8ToKR x)) (lift (d8ToKR y))).2 = (lift (d8ToKR (x * y))).2 := by
    intro x y
    have hmul := d8_mul_toKR x y
    dsimp only [lift, d16Mul]
    rw [hmul]
  have h4_neg : -(4 : ZMod 8) = 4 := by decide
  have h4_mul : ∀ r : ZMod 2, (if r = 0 then (4 : ZMod 8) else -(4 : ZMod 8)) = 4 := by
    intro r; fin_cases r <;> decide
  have hassoc_fst := congrArg Prod.fst
    (h16_assoc (lift (d8ToKR g)) (lift (d8ToKR h)) (lift (d8ToKR l)))
  -- Compute LHS and RHS of hassoc_fst
  have hL : (d16Mul (d16Mul (lift (d8ToKR g)) (lift (d8ToKR h))) (lift (d8ToKR l))).1 =
      (lift (d8ToKR (g * h * l))).1 +
      (if d8C3 (g, h) = 1 then (4 : ZMod 8) else 0) +
      (if d8C3 (g * h, l) = 1 then (4 : ZMod 8) else 0) := by
    change (d16Mul (lift (d8ToKR g)) (lift (d8ToKR h))).1 +
      (if (d16Mul (lift (d8ToKR g)) (lift (d8ToKR h))).2 = 0
        then (lift (d8ToKR l)).1 else -(lift (d8ToKR l)).1) = _
    rw [hstep g h, hstep_snd g h]
    have hghl := hstep (g * h) l
    change (lift (d8ToKR (g * h))).1 +
      (if (lift (d8ToKR (g * h))).2 = 0 then (lift (d8ToKR l)).1 else -(lift (d8ToKR l)).1) =
      (lift (d8ToKR (g * h * l))).1 + (if d8C3 (g * h, l) = 1 then (4 : ZMod 8) else 0) at hghl
    linear_combination hghl
  have hR : (d16Mul (lift (d8ToKR g)) (d16Mul (lift (d8ToKR h)) (lift (d8ToKR l)))).1 =
      (lift (d8ToKR (g * (h * l)))).1 +
      (if d8C3 (h, l) = 1 then (4 : ZMod 8) else 0) +
      (if d8C3 (g, h * l) = 1 then (4 : ZMod 8) else 0) := by
    change (lift (d8ToKR g)).1 +
      (if (lift (d8ToKR g)).2 = 0
        then (d16Mul (lift (d8ToKR h)) (lift (d8ToKR l))).1
        else -(d16Mul (lift (d8ToKR h)) (lift (d8ToKR l))).1) = _
    rw [hstep h l]
    have hsplit : (if (lift (d8ToKR g)).2 = 0
        then (lift (d8ToKR (h * l))).1 + (if d8C3 (h, l) = 1 then (4 : ZMod 8) else 0)
        else -((lift (d8ToKR (h * l))).1 + (if d8C3 (h, l) = 1 then (4 : ZMod 8) else 0))) =
      (if (lift (d8ToKR g)).2 = 0 then (lift (d8ToKR (h * l))).1 else -(lift (d8ToKR (h * l))).1) +
      (if d8C3 (h, l) = 1 then (4 : ZMod 8) else 0) := by
      split_ifs <;> simp [h4_neg, add_comm]
    rw [hsplit]
    have hghl := hstep g (h * l)
    change (lift (d8ToKR g)).1 +
      (if (lift (d8ToKR g)).2 = 0 then (lift (d8ToKR (h * l))).1 else -(lift (d8ToKR (h * l))).1) =
      (lift (d8ToKR (g * (h * l)))).1 + (if d8C3 (g, h * l) = 1 then (4 : ZMod 8) else 0) at hghl
    linear_combination hghl
  rw [hL, hR, mul_assoc] at hassoc_fst
  have h4eq :
      (if d8C3 (g, h) = 1 then (4 : ZMod 8) else 0) +
      (if d8C3 (g * h, l) = 1 then (4 : ZMod 8) else 0) =
      (if d8C3 (h, l) = 1 then (4 : ZMod 8) else 0) +
      (if d8C3 (g, h * l) = 1 then (4 : ZMod 8) else 0) := by
    linear_combination hassoc_fst
  -- Now map ZMod 2 values: each d8C3 is in {0, 1}, and 4*a = 4*b in ZMod 8 ↔ a = b in ZMod 2!
  have hfin : ∀ a b c d : ZMod 2,
      (if a = 1 then (4 : ZMod 8) else 0) + (if b = 1 then (4 : ZMod 8) else 0) =
      (if c = 1 then (4 : ZMod 8) else 0) + (if d = 1 then (4 : ZMod 8) else 0) →
      c - b + d - a = 0 := by
    decide
  exact hfin _ _ _ _ h4eq

private def d8C1_coc : Z2 (trivAct D8 (ZMod 2)) :=
  ⟨fun p => Multiplicative.toAdd p.1.right * Multiplicative.toAdd p.2.right, fun g h l => by
    dsimp only [trivAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.id_apply]
    have h1 : Multiplicative.toAdd (g * h).right =
        Multiplicative.toAdd g.right + Multiplicative.toAdd h.right := toAdd_mul _ _
    have h2 : Multiplicative.toAdd (h * l).right =
        Multiplicative.toAdd h.right + Multiplicative.toAdd l.right := toAdd_mul _ _
    rw [h1, h2]; ring⟩

private lemma d8_ab_add (g h : D8) :
    Multiplicative.toAdd (g * h).left.1 + Multiplicative.toAdd (g * h).left.2 =
    (Multiplicative.toAdd g.left.1 + Multiplicative.toAdd g.left.2) +
    (Multiplicative.toAdd h.left.1 + Multiplicative.toAdd h.left.2) := by
  change Multiplicative.toAdd (g.left.1 * (d8Act g.right h.left).1) +
    Multiplicative.toAdd (g.left.2 * (d8Act g.right h.left).2) = _
  rw [toAdd_mul, toAdd_mul]
  rcases zmod2_cases (Multiplicative.toAdd g.right) with hr | hr
  · simp only [d8Act, MonoidHom.coe_mk, OneHom.coe_mk, hr, ↓reduceIte, MulAut.one_apply]; ring
  · simp only [d8Act, MonoidHom.coe_mk, OneHom.coe_mk, hr, zmod2_one_ne_zero, ↓reduceIte,
      swapAut, MulEquiv.coe_mk, Equiv.coe_fn_mk]; ring

private def d8C2_coc : Z2 (trivAct D8 (ZMod 2)) :=
  ⟨fun p => (Multiplicative.toAdd p.1.left.1 + Multiplicative.toAdd p.1.left.2) *
            (Multiplicative.toAdd p.2.left.1 + Multiplicative.toAdd p.2.left.2), fun g h l => by
    dsimp only [trivAct, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.id_apply]
    rw [d8_ab_add g h, d8_ab_add h l]; ring⟩

private def d8C3_coc : Z2 (trivAct D8 (ZMod 2)) :=
  ⟨d8C3, d8C3_is_cocycle⟩

private lemma d8_h2_equiv :
    Nonempty (H2 (trivAct D8 (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 × ZMod 2) := by
  let t1 : D8 := d8T
  let t2 : D8 := d8T * d8T
  let t3 : D8 := t2 * d8T
  let Φ : Z2 (trivAct D8 (ZMod 2)) →ₗ[ZMod 2] ZMod 2 × ZMod 2 × ZMod 2 :=
    { toFun := fun f =>
        (f.1 (d8S, d8S) + f.1 (1, 1),
         f.1 (d8X, d8X) + f.1 (1, 1),
         f.1 (t1, t1) + f.1 (t2, t1) + f.1 (t3, t1) + f.1 (1, 1))
      map_add' := fun u v => by
        apply Prod.ext
        · simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add]; ring
        · apply Prod.ext
          · simp only [Submodule.coe_add, Pi.add_apply, Prod.snd_add, Prod.fst_add]; ring
          · simp only [Submodule.coe_add, Pi.add_apply, Prod.snd_add]; ring
      map_smul' := fun c v => by
        apply Prod.ext
        · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst]; ring
        · apply Prod.ext
          · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Prod.smul_snd, Prod.smul_fst]; ring
          · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]; ring }
  have hs2 : d8S * d8S = 1 := by
    apply SemidirectProduct.ext
    · simp [d8S]
    · change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; congr 1
  have hx2 : d8X * d8X = 1 := by
    apply SemidirectProduct.ext
    · apply Prod.ext
      · change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; congr 1
      · simp [d8X, v4X]
    · simp [d8X]
  have ht1_kr : d8ToKR t1 = (1, 0) := d8_toKR_T
  have ht2_kr : d8ToKR t2 = (2, 0) := by
    change d8ToKR (t1 * t1) = _; rw [d8_mul_toKR, ht1_kr]; decide
  have ht3_kr : d8ToKR t3 = (3, 0) := by
    change d8ToKR (t2 * t1) = _; rw [d8_mul_toKR, ht2_kr, ht1_kr]; decide
  have ht4 : t3 * t1 = 1 := by
    apply d8_toKR_inj
    rw [d8_mul_toKR, ht3_kr, ht1_kr, d8_toKR_one]
    decide
  refine ⟨h2EquivOfInvariant Φ ?_ ?_ ?_⟩
  · rintro _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker]
    apply Prod.ext
    · change (α d8S - α (d8S * d8S) + α d8S) + (α 1 - α (1 * 1) + α 1) = 0
      rw [hs2, mul_one]; simp only [zmod2_sub_eq_add]
      linear_combination zmod2_add_self (α d8S) + 2 * zmod2_add_self (α 1)
    · apply Prod.ext
      · change (α d8X - α (d8X * d8X) + α d8X) + (α 1 - α (1 * 1) + α 1) = 0
        rw [hx2, mul_one]; simp only [zmod2_sub_eq_add]
        linear_combination zmod2_add_self (α d8X) + 2 * zmod2_add_self (α 1)
      · change (α t1 - α (t1 * t1) + α t1) + (α t1 - α (t2 * t1) + α t2) +
          (α t1 - α (t3 * t1) + α t3) + (α 1 - α (1 * 1) + α 1) = 0
        have h12 : t1 * t1 = t2 := rfl
        have h23 : t2 * t1 = t3 := rfl
        rw [h12, h23, ht4, mul_one]; simp only [zmod2_sub_eq_add]
        linear_combination 2 * zmod2_add_self (α t1) + zmod2_add_self (α t2) +
          zmod2_add_self (α t3) + 2 * zmod2_add_self (α 1)
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    have hf1 : f.1 (d8S, d8S) + f.1 (1, 1) = 0 := congrArg Prod.fst hf
    have hf2 : f.1 (d8X, d8X) + f.1 (1, 1) = 0 := congrArg (fun p => p.2.1) hf
    have hf3 : f.1 (t1, t1) + f.1 (t2, t1) + f.1 (t3, t1) + f.1 (1, 1) = 0 :=
      congrArg (fun p => p.2.2) hf
    let ts : D8 × ZMod 2 := (d8S, 0)
    let tx : D8 × ZMod 2 := (d8X, 0)
    let tt : D8 × ZMod 2 := extMul f tx ts
    have hts2 : extMul f ts ts = extOne f := by
      apply Prod.ext
      · exact hs2
      · change 0 + 0 + f.1 (d8S, d8S) = f.1 (1, 1)
        rw [zero_add, zero_add]
        exact zmod2_eq_of_add_eq_zero hf1
    have htx2 : extMul f tx tx = extOne f := by
      apply Prod.ext
      · exact hx2
      · change 0 + 0 + f.1 (d8X, d8X) = f.1 (1, 1)
        rw [zero_add, zero_add]
        exact zmod2_eq_of_add_eq_zero hf2
    have htt_fst : tt.1 = t1 := rfl
    have htt4 : extPow f tt 4 = extOne f := by
      apply Prod.ext
      · change 1 * t1 * t1 * t1 * t1 = 1
        rw [one_mul]; exact ht4
      · change (((f.1 (1, 1) + tt.2 + f.1 (1, t1)) + tt.2 + f.1 (1 * t1, t1)) +
          tt.2 + f.1 (1 * t1 * t1, t1)) + tt.2 + f.1 (1 * t1 * t1 * t1, t1) = f.1 (1, 1)
        rw [one_mul, cocycle2_one_left f t1]
        have he2 : t1 * t1 = t2 := rfl
        have he3 : t2 * t1 = t3 := rfl
        rw [he2, he3]
        exact zmod2_eq_of_add_eq_zero (by linear_combination hf3 + 2 * zmod2_add_self tt.2 + zmod2_add_self (f.1 (1, 1)))
    -- Show ts * tt = tt^3 * ts
    have hts_tt_ts : extMul f (extMul f (extMul f ts tt) ts) tt = extOne f := by
      calc extMul f (extMul f (extMul f ts tt) ts) tt
          = extMul f ts (extMul f tx (extMul f (extMul f ts ts) (extMul f tx ts))) := by
              simp only [tt, extMul_assoc]
        _ = extMul f ts (extMul f (extMul f tx tx) ts) := by
              rw [hts2, extMul_one_left, extMul_assoc]
        _ = extMul f ts ts := by rw [htx2, extMul_one_left]
        _ = extOne f := hts2
    have hrel' : extMul f ts tt = extMul f (extPow f tt 3) ts := by
      have h1 : extMul f (extMul f ts tt) ts = extPow f tt 3 := by
        calc extMul f (extMul f ts tt) ts
            = extMul f (extMul f (extMul f ts tt) ts) (extOne f) := (extMul_one_right f _).symm
          _ = extMul f (extMul f (extMul f ts tt) ts) (extPow f tt 4) := by rw [htt4]
          _ = extMul f (extMul f (extMul f (extMul f ts tt) ts) tt) (extPow f tt 3) := by
                rw [show (4 : ℕ) = 1 + 3 from rfl, extPow_add, extPow_one]; simp only [extMul_assoc]
          _ = extMul f (extOne f) (extPow f tt 3) := by rw [hts_tt_ts]
          _ = extPow f tt 3 := extMul_one_left f _
      calc extMul f ts tt
          = extMul f (extMul f ts tt) (extOne f) := (extMul_one_right f _).symm
        _ = extMul f (extMul f ts tt) (extMul f ts ts) := by rw [hts2]
        _ = extMul f (extMul f (extMul f ts tt) ts) ts := (extMul_assoc f _ _ _).symm
        _ = extMul f (extPow f tt 3) ts := by rw [h1]
    have hcomm : ∀ k : ℕ, extMul f ts (extPow f tt k) = extMul f (extPow f tt (3 * k)) ts := by
      intro k; induction k with
      | zero => simp [extPow, extMul_one_left, extMul_one_right]
      | succ k ih =>
        rw [extPow, ← extMul_assoc, ih, extMul_assoc, hrel', ← extMul_assoc, ← extPow_add]
        have : 3 * k + 3 = 3 * (k + 1) := by ring
        rw [this]
    have hts_pow2 : extPow f ts 2 = extOne f := by simpa [extPow, extMul_one_left] using hts2
    let ψ : D8 → D8 × ZMod 2 := fun g =>
      extMul f (extPow f tt (d8ToKR g).1.val) (extPow f ts (d8ToKR g).2.val)
    have hkr_eval : ∀ k : ZMod 4, ∀ r : ZMod 2,
        d8ToKR ((extMul f (extPow f tt k.val) (extPow f ts r.val)).1) = (k, r) := by
      intro k r
      have hkt : ∀ n : ℕ, d8ToKR (extPow f tt n).1 = ((n : ZMod 4), 0) := by
        intro n; induction n with
        | zero => exact d8_toKR_one
        | succ n ih =>
          change d8ToKR ((extPow f tt n).1 * t1) = _
          rw [d8_mul_toKR, ih, ht1_kr]
          simp [Nat.cast_succ]
      have hrs : ∀ m : ℕ, d8ToKR (extPow f ts m).1 = (0, (m : ZMod 2)) := by
        intro m; induction m with
        | zero => exact d8_toKR_one
        | succ m ih =>
          change d8ToKR ((extPow f ts m).1 * d8S) = _
          rw [d8_mul_toKR, ih, d8_toKR_S]
          simp [Nat.cast_succ]
      change d8ToKR ((extPow f tt k.val).1 * (extPow f ts r.val).1) = (k, r)
      rw [d8_mul_toKR, hkt, hrs]
      simp
    refine mem_range_d1_of_section f ψ ?_ ?_
    · intro g
      exact d8_toKR_inj (hkr_eval _ _)
    · intro g h
      dsimp only [ψ]
      have hmul := d8_mul_toKR g h
      rw [hmul]
      set k1 := (d8ToKR g).1
      set r1 := (d8ToKR g).2
      set k2 := (d8ToKR h).1
      set r2 := (d8ToKR h).2
      rcases zmod2_cases r1 with hr1 | hr1
      · rw [hr1]
        have hr1v : (0 : ZMod 2).val = 0 := rfl
        have hk : (k1 + k2).val = (k1.val + k2.val) % 4 := ZMod.val_add k1 k2
        simp only [↓reduceIte, zero_add, hr1v, hk, extPow, extMul_one_right]
        rw [← extPow_mod f tt htt4, extPow_add, extMul_assoc]
      · rw [hr1]
        have hr1v : (1 : ZMod 2).val = 1 := rfl
        have hk : (k1 + -k2).val = (k1.val + 3 * k2.val) % 4 := by
          rw [zmod4_neg_eq_three_mul k2, ZMod.val_add, ZMod.val_mul]
          have h3 : (3 : ZMod 4).val = 3 := by decide
          rw [h3, Nat.add_mod_mod]
        have hr : (1 + r2).val = (1 + r2.val) % 2 := by
          rw [ZMod.val_add]; rfl
        simp only [zmod2_one_ne_zero, ↓reduceIte, hr1v, hk, hr, extPow_one]
        rw [← extPow_mod f tt htt4, ← extPow_mod f ts hts_pow2]
        calc extMul f (extPow f tt (k1.val + 3 * k2.val)) (extPow f ts (1 + r2.val))
            = extMul f (extMul f (extPow f tt k1.val) (extPow f tt (3 * k2.val)))
                       (extMul f ts (extPow f ts r2.val)) := by
                rw [extPow_add, extPow_add, extPow_one]
          _ = extMul f (extPow f tt k1.val)
                (extMul f (extMul f (extPow f tt (3 * k2.val)) ts) (extPow f ts r2.val)) := by
                simp only [extMul_assoc]
          _ = extMul f (extPow f tt k1.val)
                (extMul f (extMul f ts (extPow f tt k2.val)) (extPow f ts r2.val)) := by
                rw [← hcomm]
          _ = extMul f (extMul f (extPow f tt k1.val) ts)
                       (extMul f (extPow f tt k2.val) (extPow f ts r2.val)) := by
                simp only [extMul_assoc]
  · intro ⟨u, v, w⟩
    refine ⟨u • d8C1_coc + v • d8C2_coc + w • d8C3_coc, ?_⟩
    have ht1_val : t1 = ⟨(Multiplicative.ofAdd 1, 1), Multiplicative.ofAdd 1⟩ := by
      apply d8_toKR_inj; rw [ht1_kr]; simp only [d8ToKR, d8K, toAdd_ofAdd, toAdd_one]; decide
    have ht2_val : t2 = ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), 1⟩ := by
      apply d8_toKR_inj; rw [ht2_kr]; simp only [d8ToKR, d8K, toAdd_ofAdd, toAdd_one]; decide
    have ht3_val : t3 = ⟨(1, Multiplicative.ofAdd 1), Multiplicative.ofAdd 1⟩ := by
      apply d8_toKR_inj; rw [ht3_kr]; simp only [d8ToKR, d8K, toAdd_ofAdd, toAdd_one]; decide
    have hc1 : Φ d8C1_coc = (1, 0, 0) := by
      apply Prod.ext
      · change Multiplicative.toAdd d8S.right * Multiplicative.toAdd d8S.right +
          Multiplicative.toAdd (1 : D8).right * Multiplicative.toAdd (1 : D8).right = 1
        simp [d8S]
      · apply Prod.ext
        · change Multiplicative.toAdd d8X.right * Multiplicative.toAdd d8X.right +
            Multiplicative.toAdd (1 : D8).right * Multiplicative.toAdd (1 : D8).right = 0
          simp [d8X]
        · change Multiplicative.toAdd t1.right * Multiplicative.toAdd t1.right +
            Multiplicative.toAdd t2.right * Multiplicative.toAdd t1.right +
            Multiplicative.toAdd t3.right * Multiplicative.toAdd t1.right +
            Multiplicative.toAdd (1 : D8).right * Multiplicative.toAdd (1 : D8).right = 0
          rw [ht1_val, ht2_val, ht3_val]
          simp only [SemidirectProduct.one_right, toAdd_one, toAdd_ofAdd]
          decide
    have hc2 : Φ d8C2_coc = (0, 1, 0) := by
      apply Prod.ext
      · change (Multiplicative.toAdd d8S.left.1 + Multiplicative.toAdd d8S.left.2) *
          (Multiplicative.toAdd d8S.left.1 + Multiplicative.toAdd d8S.left.2) +
          (Multiplicative.toAdd (1 : D8).left.1 + Multiplicative.toAdd (1 : D8).left.2) *
          (Multiplicative.toAdd (1 : D8).left.1 + Multiplicative.toAdd (1 : D8).left.2) = 0
        simp [d8S]
      · apply Prod.ext
        · change (Multiplicative.toAdd d8X.left.1 + Multiplicative.toAdd d8X.left.2) *
            (Multiplicative.toAdd d8X.left.1 + Multiplicative.toAdd d8X.left.2) +
            (Multiplicative.toAdd (1 : D8).left.1 + Multiplicative.toAdd (1 : D8).left.2) *
            (Multiplicative.toAdd (1 : D8).left.1 + Multiplicative.toAdd (1 : D8).left.2) = 1
          simp [d8X, v4X]
        · change (Multiplicative.toAdd t1.left.1 + Multiplicative.toAdd t1.left.2) *
            (Multiplicative.toAdd t1.left.1 + Multiplicative.toAdd t1.left.2) +
            (Multiplicative.toAdd t2.left.1 + Multiplicative.toAdd t2.left.2) *
            (Multiplicative.toAdd t1.left.1 + Multiplicative.toAdd t1.left.2) +
            (Multiplicative.toAdd t3.left.1 + Multiplicative.toAdd t3.left.2) *
            (Multiplicative.toAdd t1.left.1 + Multiplicative.toAdd t1.left.2) +
            (Multiplicative.toAdd (1 : D8).left.1 + Multiplicative.toAdd (1 : D8).left.2) *
            (Multiplicative.toAdd (1 : D8).left.1 + Multiplicative.toAdd (1 : D8).left.2) = 0
          rw [ht1_val, ht2_val, ht3_val]
          simp only [SemidirectProduct.one_left, Prod.fst_one, Prod.snd_one, toAdd_one, toAdd_ofAdd]
          decide
    have hc3 : Φ d8C3_coc = (0, 0, 1) := by
      apply Prod.ext
      · change d8C3 (d8S, d8S) + d8C3 (1, 1) = 0
        simp only [d8C3, d8_toKR_S, d8_toKR_one]; decide
      · apply Prod.ext
        · change d8C3 (d8X, d8X) + d8C3 (1, 1) = 0
          simp only [d8C3, d8_toKR_X, d8_toKR_one]; decide
        · change d8C3 (t1, t1) + d8C3 (t2, t1) + d8C3 (t3, t1) + d8C3 (1, 1) = 1
          simp only [d8C3, ht1_kr, ht2_kr, ht3_kr, d8_toKR_one]; decide
    simp only [map_add, map_smul, hc1, hc2, hc3]
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp

/-! ### Putting All Three Parts Together -/

private lemma part2_m16 :
    (m16Act (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1) ∧
    (Function.Injective (pullbackH0 (SemidirectProduct.rightHom : M16 →* C2) (ZMod 2)) ∧
     Function.Injective (pullbackH1 (SemidirectProduct.rightHom : M16 →* C2) (ZMod 2)) ∧
     Function.Injective (pullbackH2 (SemidirectProduct.rightHom : M16 →* C2) (ZMod 2))) ∧
    (Module.finrank (ZMod 2) (H2 (actH0 m16Act (ZMod 2))) = 1 ∧
     Module.finrank (ZMod 2) (H1 (actH1 m16Act (ZMod 2))) = 1 ∧
     Module.finrank (ZMod 2) (H0 (actH2 m16Act (ZMod 2))) = 1) ∧
    (Module.finrank (ZMod 2) (H2 (trivAct M16 (ZMod 2))) = 2) ∧
    (pullbackH2 (SemidirectProduct.inl : C8 →* M16) (ZMod 2) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- m16Act nontrivial
    intro h
    have h1 := MulEquiv.congr_fun h (Multiplicative.ofAdd (1 : ZMod 8))
    simp only [m16Act, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      zmod2_one_ne_zero, ↓reduceIte, mul5Aut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      MulAut.one_apply] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simp only [toAdd_ofAdd, mul_one] at h2
    exact absurd h2 (by decide)
  · -- split projection gives injective pullbacks
    have hsec : (SemidirectProduct.rightHom : M16 →* C2).comp SemidirectProduct.inr =
        MonoidHom.id C2 := SemidirectProduct.rightHom_comp_inr
    exact ⟨pullbackH0_injective_of_section _ _ hsec _,
           pullbackH1_injective_of_section _ _ hsec _,
           pullbackH2_injective_of_section _ _ hsec _⟩
  · -- E2 page dimensions: 1, 1, 1
    refine ⟨?_, ?_, ?_⟩
    · -- finrank H2 (actH0 m16Act) = 1
      let e0 : H0 (trivAct C8 (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, fun _ => rfl⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have iso := (h2TrivIso (actH0 m16Act (ZMod 2)) (trivAct C2 (ZMod 2)) e0
        (fun _ _ => rfl)).trans h2C2Equiv
      rw [iso.finrank_eq, finrank_zmod2_self]
    · -- finrank H1 (actH1 m16Act) = 1
      have heq : ∀ q : C2, ∀ m : H1 (trivAct C8 (ZMod 2)),
          h1C8Equiv (actH1 m16Act (ZMod 2) q m) = trivAct C2 (ZMod 2) q (h1C8Equiv m) := by
        intro q m
        refine Submodule.Quotient.induction_on _ m fun f => ?_
        rcases zmod2_cases (Multiplicative.toAdd q) with hq | hq
        · have hq' : q = 1 := by simpa using congrArg Multiplicative.ofAdd hq
          subst hq'; rw [map_one]; rfl
        · have hq' : q = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd hq
          subst hq'
          have hinv : (m16Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ = mul5Aut := by
            simp only [m16Act, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
              zmod2_one_ne_zero, ↓reduceIte]
            ext x; rfl
          change f.1 ((m16Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ (Multiplicative.ofAdd 1)) =
            f.1 (Multiplicative.ofAdd 1)
          rw [hinv]
          change f.1 (Multiplicative.ofAdd (5 : ZMod 8)) = f.1 (Multiplicative.ofAdd 1)
          have h5 : Multiplicative.ofAdd (5 : ZMod 8) =
              Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 *
              Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := by
            simp only [← ofAdd_add]; congr 1
          rw [h5]
          have ha := f.2
          simp only [trivAct] at ha
          rw [ha, ha, ha, ha]
          linear_combination 2 * zmod2_add_self (f.1 (Multiplicative.ofAdd 1))
      have iso := (h1Iso (actH1 m16Act (ZMod 2)) (trivAct C2 (ZMod 2)) h1C8Equiv heq).trans h1C2Equiv
      rw [iso.finrank_eq, finrank_zmod2_self]
    · -- finrank H0 (actH2 m16Act) = 1
      have htop : H0 (actH2 m16Act (ZMod 2)) = ⊤ := by
        rw [eq_top_iff]
        intro x _ q
        have hinj : Function.Injective (actH2 m16Act (ZMod 2) q) := by
          have hleft : (actH2 m16Act (ZMod 2) q⁻¹).comp (actH2 m16Act (ZMod 2) q) = LinearMap.id := by
            change (actH2 m16Act (ZMod 2) q⁻¹ * actH2 m16Act (ZMod 2) q) = 1
            rw [← map_mul, inv_mul_cancel, map_one]
          exact Function.LeftInverse.injective (fun y => LinearMap.congr_fun hleft y)
        apply h2C8Equiv.injective
        rcases zmod2_cases (h2C8Equiv x) with hu | hu
        · have hx0 : x = 0 := h2C8Equiv.injective (by rw [map_zero]; exact hu)
          rw [hx0, map_zero]
        · have hxne : x ≠ 0 := by
            intro hx0; rw [hx0, map_zero] at hu; exact zmod2_one_ne_zero hu.symm
          have hne' : h2C8Equiv (actH2 m16Act (ZMod 2) q x) ≠ 0 := by
            intro h0
            have : actH2 m16Act (ZMod 2) q x = 0 := h2C8Equiv.injective (by rw [map_zero]; exact h0)
            exact hxne (hinj (this.trans (map_zero _).symm))
          rcases zmod2_cases (h2C8Equiv (actH2 m16Act (ZMod 2) q x)) with hv | hv
          · exact absurd hv hne'
          · rw [hv, hu]
      rw [htop]
      have iso := (Submodule.topEquiv (R := ZMod 2) (M := H2 (trivAct C8 (ZMod 2)))).trans h2C8Equiv
      rw [iso.finrank_eq, finrank_zmod2_self]
  · -- finrank H2 M16 = 2
    rcases m16_h2_equiv with ⟨e⟩
    rw [e.finrank_eq, finrank_zmod2_prod, finrank_zmod2_self]
  · -- pullbackH2 inl = 0
    -- Every class in H2 M16 is u • [c1] + v • [c2], and both c1, c2 vanish on range inl!
    rcases m16_h2_equiv with ⟨_⟩
    -- Use explicit decomposition via m16_h2_equiv's Φ! Better: prove directly via kernel of Φ_M16?
    -- Wait: we can just show every f ∈ Z2 M16 has pullbackZ2 inl f ∈ range (d1 C8)!
    -- Look! By h2C8Equiv, pullbackZ2 inl f ∈ range (d1 C8) ↔ h2C8Equiv [pullbackZ2 inl f] = 0!
    -- Even better: for ANY f ∈ Z2 M16, in the central extension E = M16 ×_f ZMod 2,
    -- tilde_b * tilde_a = tilde_a^5 * tilde_b + ε => tilde_a^25 = tilde_a => tilde_a^8 = 1_E!
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    change Submodule.Quotient.mk (pullbackZ2 (SemidirectProduct.inl : C8 →* M16) (ZMod 2) f) = 0
    apply h2C8Equiv.injective
    rw [map_zero]
    -- Show extPow f (m16A, 0) 8 = extOne f for ANY f ∈ Z2 M16!
    let ta : M16 × ZMod 2 := (m16A, 0)
    let tb : M16 × ZMod 2 := (m16B, 0)
    -- In E = M16 ×_f ZMod 2, tb * tb = (1, z_b) is central of order 2,
    -- and tb * ta = (m16Ak 5 * m16B, f(b,a)) = (ta^5 * tb) shifted by ε in ZMod 2!
    let z_b : ZMod 2 := f.1 (m16B, m16B) + f.1 (1, 1)
    let shift : ZMod 2 → (M16 × ZMod 2) → (M16 × ZMod 2) := fun u p => (p.1, p.2 + u)
    have hshift_l : ∀ u p q, extMul f (shift u p) q = shift u (extMul f p q) := by
      intro u p q; apply Prod.ext; · rfl
      · change p.2 + u + q.2 + f.1 (p.1, q.1) = p.2 + q.2 + f.1 (p.1, q.1) + u; ring
    have hshift_r : ∀ u p q, extMul f p (shift u q) = shift u (extMul f p q) := by
      intro u p q; apply Prod.ext; · rfl
      · change p.2 + (q.2 + u) + f.1 (p.1, q.1) = p.2 + q.2 + f.1 (p.1, q.1) + u; ring
    have hshift_add : ∀ u v p, shift u (shift v p) = shift (u + v) p := by
      intro u v p; apply Prod.ext; · rfl
      · change p.2 + v + u = p.2 + (u + v); ring
    have hshift_zero : ∀ p, shift 0 p = p := by
      intro p; apply Prod.ext; · rfl
      · change p.2 + 0 = p.2; ring
    have htb2 : extMul f tb tb = shift z_b (extOne f) := by
      apply Prod.ext
      · apply SemidirectProduct.ext
        · change 1 * m16Act _ 1 = 1; rw [map_one, one_mul]
        · change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; congr 1
      · change 0 + 0 + f.1 (m16B, m16B) = f.1 (1, 1) + (f.1 (m16B, m16B) + f.1 (1, 1))
        rw [zero_add, zero_add]
        exact zmod2_eq_add_add_left _ _
    let eps : ZMod 2 := (extMul f tb ta).2 + (extMul f (extPow f ta 5) tb).2
    have hrel : extMul f tb ta = shift eps (extMul f (extPow f ta 5) tb) := by
      apply Prod.ext
      · change m16B * m16A = (extPow f ta 5).1 * m16B
        rw [m16_extPow_A_fst]
        apply SemidirectProduct.ext
        · change 1 * m16Act (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 8)) =
            Multiplicative.ofAdd (5 : ZMod 8) * m16Act 1 1
          simp [m16Act, mul5Aut]
        · simp [m16A, m16B, m16Ak]
      · change (extMul f tb ta).2 = (extMul f (extPow f ta 5) tb).2 +
          ((extMul f tb ta).2 + (extMul f (extPow f ta 5) tb).2)
        exact zmod2_eq_add_add_left _ _
    have hcomm : ∀ k : ℕ, extMul f tb (extPow f ta k) =
        shift ((k : ZMod 2) * eps) (extMul f (extPow f ta (5 * k)) tb) := by
      intro k; induction k with
      | zero => simp [extPow, extMul_one_left, extMul_one_right, hshift_zero]
      | succ k ih =>
        rw [extPow, ← extMul_assoc, ih, hshift_l, extMul_assoc, hrel, hshift_r, hshift_add,
          ← extMul_assoc, ← extPow_add]
        have h5 : 5 * k + 5 = 5 * (k + 1) := by ring
        have he : (k : ZMod 2) * eps + eps = ((k + 1 : ℕ) : ZMod 2) * eps := by
          rw [Nat.cast_succ]; ring
        rw [h5, he]
    -- Now conjugate ta twice by tb: shift z_b ta = (tb^2) * ta = shift (6*eps + z_b) ta^25!
    have hta25 : extPow f ta 25 = ta := by
      have hL : extMul f (extMul f tb tb) ta = shift z_b ta := by
        rw [htb2, hshift_l, extMul_one_left]
      have hR : extMul f (extMul f tb tb) ta = shift z_b (extPow f ta 25) := by
        calc extMul f (extMul f tb tb) ta
            = extMul f tb (extMul f tb ta) := extMul_assoc f _ _ _
          _ = extMul f tb (shift eps (extMul f (extPow f ta 5) tb)) := by rw [hrel]
          _ = shift eps (extMul f (extMul f tb (extPow f ta 5)) tb) := by
                rw [hshift_r, extMul_assoc]
          _ = shift eps (extMul f (shift ((5 : ZMod 2) * eps)
                (extMul f (extPow f ta (5 * 5)) tb)) tb) := by
                rw [hcomm 5]; rfl
          _ = shift (eps + (5 : ZMod 2) * eps)
                (extMul f (extPow f ta 25) (extMul f tb tb)) := by
                rw [hshift_l, hshift_add, extMul_assoc]
          _ = shift (eps + (5 : ZMod 2) * eps + z_b) (extPow f ta 25) := by
                rw [htb2, hshift_r, extMul_one_right, hshift_add]
          _ = shift z_b (extPow f ta 25) := by
                congr 1
                have h6 : eps + (5 : ZMod 2) * eps = 0 := by
                  have : (1 : ZMod 2) + 5 = 0 := by decide
                  linear_combination eps * this
                rw [h6, zero_add]
      have hshift_inj : ∀ u p q, shift u p = shift u q → p = q := by
        intro u ⟨p1, p2⟩ ⟨q1, q2⟩ h
        have h1 : p1 = q1 := congrArg Prod.fst h
        have h2 : p2 + u = q2 + u := congrArg Prod.snd h
        exact Prod.ext h1 (add_right_cancel h2)
      exact hshift_inj z_b _ _ (hL.symm.trans hR).symm
    have hta8_fst : (extPow f ta 8).1 = 1 := by
      rw [m16_extPow_A_fst]; apply SemidirectProduct.ext <;> rfl
    have hta16 : extPow f ta 16 = extOne f := by
      rw [show (16 : ℕ) = 8 + 8 from rfl, extPow_add]
      apply Prod.ext
      · simp [extMul, hta8_fst, extOne]
      · change (extPow f ta 8).2 + (extPow f ta 8).2 + f.1 ((extPow f ta 8).1, (extPow f ta 8).1) =
          f.1 (1, 1)
        rw [hta8_fst, zmod2_add_self, zero_add]
    have hta8_snd : (extPow f ta 8).2 = f.1 (1, 1) := by
      have h25 : extPow f ta 25 = extMul f (extPow f ta 8) ta := by
        rw [show (25 : ℕ) = 16 + 8 + 1 from rfl, extPow_add, extPow_add, hta16, extMul_one_left,
          extPow_one]
      rw [h25] at hta25
      have hsnd := congrArg Prod.snd hta25
      change (extPow f ta 8).2 + 0 + f.1 ((extPow f ta 8).1, m16A) = 0 at hsnd
      rw [hta8_fst, cocycle2_one_left, add_zero] at hsnd
      exact zmod2_eq_of_add_eq_zero hsnd
    -- Now note h2C8Equiv [pullbackZ2 inl f] = f(1,1) + (extPow f ta 8).2!
    have hcalc : (extPow f ta 8).2 =
        f.1 (m16Ak 1, m16A) + f.1 (m16Ak 2, m16A) + f.1 (m16Ak 3, m16A) +
        f.1 (m16Ak 4, m16A) + f.1 (m16Ak 5, m16A) + f.1 (m16Ak 6, m16A) +
        f.1 (m16Ak 7, m16A) := by
      have hm : ∀ k : ℕ, (extPow f ta k).1 = m16Ak (k : ZMod 8) := m16_extPow_A_fst f
      have hstep : ∀ k : ℕ, (extPow f ta (k + 1)).2 = (extPow f ta k).2 + f.1 (m16Ak (k : ZMod 8), m16A) := by
        intro k
        change (extPow f ta k).2 + 0 + f.1 ((extPow f ta k).1, m16A) = _
        rw [add_zero, hm k]
      rw [hstep 7, hstep 6, hstep 5, hstep 4, hstep 3, hstep 2, hstep 1, hstep 0]
      have h0 : (extPow f ta 0).2 = f.1 (1, 1) := rfl
      have hm0 : m16Ak ((0 : ℕ) : ZMod 8) = 1 := by apply SemidirectProduct.ext <;> rfl
      rw [h0, hm0, cocycle2_one_left f m16A, zmod2_add_self, zero_add]
      simp only [Nat.cast_one, Nat.cast_ofNat]
    change f.1 (SemidirectProduct.inl 1, SemidirectProduct.inl 1) +
      f.1 (m16Ak 1, m16A) + f.1 (m16Ak 2, m16A) + f.1 (m16Ak 3, m16A) +
      f.1 (m16Ak 4, m16A) + f.1 (m16Ak 5, m16A) + f.1 (m16Ak 6, m16A) +
      f.1 (m16Ak 7, m16A) = 0
    rw [map_one]
    have : f.1 (1, 1) + (extPow f ta 8).2 = 0 := by rw [hta8_snd, zmod2_add_self]
    rw [hcalc] at this
    linear_combination this

private lemma part3_d8 :
    (actH1 d8Act (ZMod 2) (Multiplicative.ofAdd (1 : ZMod 2)) ≠ LinearMap.id) ∧
    (Function.Injective (pullbackH0 (SemidirectProduct.rightHom : D8 →* C2) (ZMod 2)) ∧
     Function.Injective (pullbackH1 (SemidirectProduct.rightHom : D8 →* C2) (ZMod 2)) ∧
     Function.Injective (pullbackH2 (SemidirectProduct.rightHom : D8 →* C2) (ZMod 2))) ∧
    (Module.finrank (ZMod 2) (H2 (actH0 d8Act (ZMod 2))) = 1 ∧
     Module.finrank (ZMod 2) (H1 (actH1 d8Act (ZMod 2))) = 0 ∧
     Module.finrank (ZMod 2) (H0 (actH2 d8Act (ZMod 2))) = 2) ∧
    (Module.finrank (ZMod 2) (H2 (trivAct D8 (ZMod 2))) = 3) ∧
    (LinearMap.range (pullbackH2 (SemidirectProduct.inl : V4 →* D8) (ZMod 2)) =
      H0 (actH2 d8Act (ZMod 2))) := by
  have hact1_swap : ∀ x : H1 (trivAct V4 (ZMod 2)),
      h1V4Equiv (actH1 d8Act (ZMod 2) (Multiplicative.ofAdd (1 : ZMod 2)) x) =
        ((h1V4Equiv x).2, (h1V4Equiv x).1) := by
    intro x
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    have hinv : (d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ = swapAut := by
      simp only [d8Act, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        zmod2_one_ne_zero, ↓reduceIte]
      ext p <;> rfl
    change (f.1 ((d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ v4X),
            f.1 ((d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ v4Y)) = (f.1 v4Y, f.1 v4X)
    rw [hinv]; rfl
  have hact2_swap : ∀ x : H2 (trivAct V4 (ZMod 2)),
      h2V4Equiv (actH2 d8Act (ZMod 2) (Multiplicative.ofAdd (1 : ZMod 2)) x) =
        ((h2V4Equiv x).2.1, (h2V4Equiv x).1, (h2V4Equiv x).2.2) := by
    intro x
    refine Submodule.Quotient.induction_on _ x fun f => ?_
    have hinv : (d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ = swapAut := by
      simp only [d8Act, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        zmod2_one_ne_zero, ↓reduceIte]
      ext p <;> rfl
    change (f.1 ((d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ v4X,
                 (d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ v4X) +
            f.1 ((d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ 1,
                 (d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ 1),
            f.1 ((d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ v4Y,
                 (d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ v4Y) +
            f.1 ((d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ 1,
                 (d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ 1),
            f.1 ((d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ v4X,
                 (d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ v4Y) +
            f.1 ((d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ v4Y,
                 (d8Act (Multiplicative.ofAdd (1 : ZMod 2)))⁻¹ v4X)) =
           (f.1 (v4Y, v4Y) + f.1 (1, 1),
            f.1 (v4X, v4X) + f.1 (1, 1),
            f.1 (v4X, v4Y) + f.1 (v4Y, v4X))
    rw [hinv]
    have h1 : swapAut v4X = v4Y := rfl
    have h2 : swapAut v4Y = v4X := rfl
    have h3 : swapAut 1 = 1 := rfl
    rw [h1, h2, h3]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · dsimp only; rw [add_comm]
  have hH0_iff : ∀ x : H2 (trivAct V4 (ZMod 2)),
      x ∈ H0 (actH2 d8Act (ZMod 2)) ↔ (h2V4Equiv x).1 = (h2V4Equiv x).2.1 := by
    intro x
    constructor
    · intro hx
      have h1 := congrArg (fun y => (h2V4Equiv y).1) (hx (Multiplicative.ofAdd (1 : ZMod 2)))
      rw [hact2_swap] at h1
      exact h1.symm
    · intro hEq q
      rcases zmod2_cases (Multiplicative.toAdd q) with hq | hq
      · have hq' : q = 1 := by simpa using congrArg Multiplicative.ofAdd hq
        subst hq'; rw [map_one]; rfl
      · have hq' : q = Multiplicative.ofAdd 1 := by simpa using congrArg Multiplicative.ofAdd hq
        subst hq'
        apply h2V4Equiv.injective
        rw [hact2_swap]
        apply Prod.ext
        · exact hEq.symm
        · apply Prod.ext
          · exact hEq
          · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- actH1 d8Act nontrivial
    intro hid
    let x := h1V4Equiv.symm (1, 0)
    have h1 := congrArg h1V4Equiv (LinearMap.congr_fun hid x)
    rw [hact1_swap, LinearMap.id_apply, h1V4Equiv.apply_symm_apply] at h1
    exact zmod2_one_ne_zero (congrArg Prod.fst h1).symm
  · -- split projection gives injective pullbacks
    have hsec : (SemidirectProduct.rightHom : D8 →* C2).comp SemidirectProduct.inr =
        MonoidHom.id C2 := SemidirectProduct.rightHom_comp_inr
    exact ⟨pullbackH0_injective_of_section _ _ hsec _,
           pullbackH1_injective_of_section _ _ hsec _,
           pullbackH2_injective_of_section _ _ hsec _⟩
  · -- E2 page dimensions: 1, 0, 2
    refine ⟨?_, ?_, ?_⟩
    · -- finrank H2 (actH0 d8Act) = 1
      let e0 : H0 (trivAct V4 (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, fun _ => rfl⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have iso := (h2TrivIso (actH0 d8Act (ZMod 2)) (trivAct C2 (ZMod 2)) e0
        (fun _ _ => rfl)).trans h2C2Equiv
      rw [iso.finrank_eq, finrank_zmod2_self]
    · -- finrank H1 (actH1 d8Act) = 0
      have hsub : Subsingleton (H1 (actH1 d8Act (ZMod 2))) := by
        refine ⟨fun a b => ?_⟩
        have hzero : ∀ x : H1 (actH1 d8Act (ZMod 2)), x = 0 := by
          intro x
          refine Submodule.Quotient.induction_on _ x fun f => ?_
          rw [Submodule.Quotient.mk_eq_zero]
          let s1 : C2 := Multiplicative.ofAdd (1 : ZMod 2)
          have hf1 : f.1 1 = 0 := by
            have h := f.2 1 1
            rw [mul_one, map_one, Module.End.one_apply] at h
            have h2 := congrArg h1V4Equiv h
            rw [map_add] at h2
            apply h1V4Equiv.injective
            rw [map_zero]
            apply Prod.ext
            · have := congrArg Prod.fst h2
              rw [Prod.fst_add, zmod2_add_self] at this
              exact this
            · have := congrArg Prod.snd h2
              rw [Prod.snd_add, zmod2_add_self] at this
              exact this
          have hfs : (h1V4Equiv (f.1 s1)).1 = (h1V4Equiv (f.1 s1)).2 := by
            have h := f.2 s1 s1
            have hs12 : s1 * s1 = 1 := by
              change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; congr 1
            rw [hs12, hf1] at h
            have h2 := congrArg (fun y => (h1V4Equiv y).1) h
            rw [map_zero, map_add, Prod.fst_add, hact1_swap, Prod.fst_zero] at h2
            exact zmod2_eq_of_add_eq_zero (by linear_combination -h2)
          let m := h1V4Equiv.symm ((h1V4Equiv (f.1 s1)).1, 0)
          refine ⟨m, ?_⟩
          apply Subtype.ext; funext q
          rcases zmod2_cases (Multiplicative.toAdd q) with hq | hq
          · have hq' : q = 1 := by simpa using congrArg Multiplicative.ofAdd hq
            subst hq'
            change actH1 d8Act (ZMod 2) 1 m - m = f.1 1
            rw [map_one, Module.End.one_apply, sub_self, hf1]
          · have hq' : q = s1 := by simpa [s1] using congrArg Multiplicative.ofAdd hq
            subst hq'
            change actH1 d8Act (ZMod 2) s1 m - m = f.1 s1
            apply h1V4Equiv.injective
            rw [map_sub, hact1_swap]
            dsimp only [m]
            rw [h1V4Equiv.apply_symm_apply]
            apply Prod.ext
            · simp
            · simp [hfs]
        rw [hzero a, hzero b]
      exact Module.finrank_zero_of_subsingleton
    · -- finrank H0 (actH2 d8Act) = 2
      let e : H0 (actH2 d8Act (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
        { toFun := fun x => ((h2V4Equiv x.1).1, (h2V4Equiv x.1).2.2)
          invFun := fun p => ⟨h2V4Equiv.symm (p.1, p.1, p.2),
            (hH0_iff _).mpr (by simp [h2V4Equiv.apply_symm_apply])⟩
          left_inv := fun x => by
            apply Subtype.ext
            apply h2V4Equiv.injective
            rw [h2V4Equiv.apply_symm_apply]
            have hEq := (hH0_iff x.1).mp x.2
            apply Prod.ext
            · rfl
            · apply Prod.ext
              · exact hEq
              · rfl
          right_inv := fun p => by simp [h2V4Equiv.apply_symm_apply]
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }
      rw [e.finrank_eq, finrank_zmod2_prod, finrank_zmod2_self]
  · -- finrank H2 D8 = 3
    rcases d8_h2_equiv with ⟨e⟩
    rw [e.finrank_eq, finrank_zmod2_prod, finrank_zmod2_prod, finrank_zmod2_self]
  · -- range (pullbackH2 inl) = H0 (actH2 d8Act)
    apply le_antisymm
    · -- range ≤ H0: pullback along inl is always C2-invariant!
      rintro _ ⟨x, rfl⟩
      rw [hH0_iff]
      refine Submodule.Quotient.induction_on _ x fun f => ?_
      -- Show f(d8X, d8X) = f(d8Y, d8Y) using d8S * d8X * d8S = d8Y!
      let tx : D8 × ZMod 2 := (d8X, 0)
      let ty : D8 × ZMod 2 := (d8Y, 0)
      let ts : D8 × ZMod 2 := (d8S, 0)
      let z_s : ZMod 2 := f.1 (d8S, d8S) + f.1 (1, 1)
      let shift : ZMod 2 → (D8 × ZMod 2) → (D8 × ZMod 2) := fun u p => (p.1, p.2 + u)
      have hshift_l : ∀ u p q, extMul f (shift u p) q = shift u (extMul f p q) := by
        intro u p q; apply Prod.ext; · rfl
        · change p.2 + u + q.2 + f.1 (p.1, q.1) = p.2 + q.2 + f.1 (p.1, q.1) + u; ring
      have hshift_r : ∀ u p q, extMul f p (shift u q) = shift u (extMul f p q) := by
        intro u p q; apply Prod.ext; · rfl
        · change p.2 + (q.2 + u) + f.1 (p.1, q.1) = p.2 + q.2 + f.1 (p.1, q.1) + u; ring
      have hshift_add : ∀ u v p, shift u (shift v p) = shift (u + v) p := by
        intro u v p; apply Prod.ext; · rfl
        · change p.2 + v + u = p.2 + (u + v); ring
      have hts2 : extMul f ts ts = shift z_s (extOne f) := by
        apply Prod.ext
        · change d8S * d8S = 1
          apply d8_toKR_inj; rw [d8_mul_toKR, d8_toKR_S, d8_toKR_one]; decide
        · change 0 + 0 + f.1 (d8S, d8S) = f.1 (1, 1) + (f.1 (d8S, d8S) + f.1 (1, 1))
          rw [zero_add, zero_add]; exact zmod2_eq_add_add_left _ _
      let eps : ZMod 2 := (extMul f (extMul f ts tx) ts).2
      have hconj : extMul f (extMul f ts tx) ts = shift eps ty := by
        apply Prod.ext
        · change d8S * d8X * d8S = d8Y
          have hsx : d8ToKR (d8S * d8X) = (3, 0) := by
            rw [d8_mul_toKR, d8_toKR_S, d8_toKR_X]; decide
          apply d8_toKR_inj
          rw [d8_mul_toKR, hsx, d8_toKR_S, d8_toKR_Y]; decide
        · change (extMul f (extMul f ts tx) ts).2 = 0 + (extMul f (extMul f ts tx) ts).2
          ring
      let z_x : ZMod 2 := f.1 (d8X, d8X) + f.1 (1, 1)
      let z_y : ZMod 2 := f.1 (d8Y, d8Y) + f.1 (1, 1)
      have htx2 : extMul f tx tx = shift z_x (extOne f) := by
        apply Prod.ext
        · change d8X * d8X = 1
          apply d8_toKR_inj; rw [d8_mul_toKR, d8_toKR_X, d8_toKR_one]; decide
        · change 0 + 0 + f.1 (d8X, d8X) = f.1 (1, 1) + (f.1 (d8X, d8X) + f.1 (1, 1))
          rw [zero_add, zero_add]; exact zmod2_eq_add_add_left _ _
      have hty2 : extMul f ty ty = shift z_y (extOne f) := by
        apply Prod.ext
        · change d8Y * d8Y = 1
          apply d8_toKR_inj; rw [d8_mul_toKR, d8_toKR_Y, d8_toKR_one]; decide
        · change 0 + 0 + f.1 (d8Y, d8Y) = f.1 (1, 1) + (f.1 (d8Y, d8Y) + f.1 (1, 1))
          rw [zero_add, zero_add]; exact zmod2_eq_add_add_left _ _
      have hsq : extMul f (extMul f (extMul f ts tx) ts) (extMul f (extMul f ts tx) ts) =
          shift z_x (extOne f) := by
        calc extMul f (extMul f (extMul f ts tx) ts) (extMul f (extMul f ts tx) ts)
            = extMul f ts (extMul f tx (extMul f (extMul f ts ts) (extMul f tx ts))) := by
                simp only [extMul_assoc]
          _ = shift z_s (extMul f ts (extMul f (extMul f tx tx) ts)) := by
                rw [hts2, hshift_l, extMul_one_left, hshift_r, hshift_r, extMul_assoc]
          _ = shift (z_s + z_x) (extMul f ts ts) := by
                rw [htx2, hshift_l, extMul_one_left, hshift_r, hshift_add]
          _ = shift (z_s + z_x + z_s) (extOne f) := by
                rw [hts2, hshift_add]
          _ = shift z_x (extOne f) := by
                congr 1; exact zmod2_add_self_cancel_left z_s z_x
      have hsq2 : extMul f (extMul f (extMul f ts tx) ts) (extMul f (extMul f ts tx) ts) =
          shift z_y (extOne f) := by
        rw [hconj, hshift_l, hshift_r, hshift_add, zmod2_add_self, hty2, hshift_add, zero_add]
      have hzx_zy : z_x = z_y := by
        have hsnd := congrArg Prod.snd (hsq.symm.trans hsq2)
        change f.1 (1, 1) + z_x = f.1 (1, 1) + z_y at hsnd
        linear_combination hsnd
      change f.1 (d8X, d8X) + f.1 (SemidirectProduct.inl 1, SemidirectProduct.inl 1) =
        f.1 (d8Y, d8Y) + f.1 (SemidirectProduct.inl 1, SemidirectProduct.inl 1)
      rw [map_one]
      exact hzx_zy
    · -- H0 ≤ range: hit (u, u, w) via u • [d8C2_coc] + w • [d8C3_coc]!
      intro y hy
      have hEq := (hH0_iff y).mp hy
      let u := (h2V4Equiv y).1
      let w := (h2V4Equiv y).2.2
      refine ⟨u • Submodule.Quotient.mk d8C2_coc + w • Submodule.Quotient.mk d8C3_coc, ?_⟩
      apply h2V4Equiv.injective
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      have h2_val : h2V4Equiv (pullbackH2 (SemidirectProduct.inl : V4 →* D8) (ZMod 2)
          (Submodule.Quotient.mk d8C2_coc)) = (1, 1, 0) := by
        change (d8C2_coc.1 (d8X, d8X) + d8C2_coc.1 (SemidirectProduct.inl 1, SemidirectProduct.inl 1),
                d8C2_coc.1 (d8Y, d8Y) + d8C2_coc.1 (SemidirectProduct.inl 1, SemidirectProduct.inl 1),
                d8C2_coc.1 (d8X, d8Y) + d8C2_coc.1 (d8Y, d8X)) = (1, 1, 0)
        apply Prod.ext
        · simp [d8C2_coc, d8X, v4X]
        · apply Prod.ext
          · simp [d8C2_coc, d8Y, v4Y]
          · simp only [d8C2_coc, d8X, d8Y, v4X, v4Y, SemidirectProduct.inl, MonoidHom.coe_mk,
              OneHom.coe_mk, toAdd_ofAdd, toAdd_one]
            decide
      have h3_val : h2V4Equiv (pullbackH2 (SemidirectProduct.inl : V4 →* D8) (ZMod 2)
          (Submodule.Quotient.mk d8C3_coc)) = (0, 0, 1) := by
        change (d8C3 (d8X, d8X) + d8C3 (SemidirectProduct.inl 1, SemidirectProduct.inl 1),
                d8C3 (d8Y, d8Y) + d8C3 (SemidirectProduct.inl 1, SemidirectProduct.inl 1),
                d8C3 (d8X, d8Y) + d8C3 (d8Y, d8X)) = (0, 0, 1)
        rw [map_one]
        apply Prod.ext
        · simp only [d8C3, d8_toKR_X, d8_toKR_one]; decide
        · apply Prod.ext
          · simp only [d8C3, d8_toKR_Y, d8_toKR_one]; decide
          · simp only [d8C3, d8_toKR_X, d8_toKR_Y]; decide
      rw [h2_val, h3_val]
      apply Prod.ext
      · simp [u]
      · apply Prod.ext
        · simp [u, hEq]
        · simp [w]

end OMA.P_mo_248686

theorem OMA.solution : type_of% @OMA.S_mo_248686.main :=
  ⟨OMA.P_mo_248686.part1_coalgebra, OMA.P_mo_248686.part2_m16, OMA.P_mo_248686.part3_d8⟩
