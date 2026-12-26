import OMAStatements.S_mo_157344

/-!
# Disproof of MO 157344: Equivariant cyclic cohomology vs equivariant de Rham homology

Source: https://mathoverflow.net/questions/157344

We refute the `G`-equivariant Connes relation for the polynomial ring `A = ℂ[x, y]` over `ℂ²`
with the 1-dimensional Abelian Lie algebra `G` (`AbelianC ≃ ℂ` with zero bracket) acting via the
locally nilpotent derivation `D = y² ∂_x` (`D(x) = y²`, `D(y) = 0`), at degree `k = 2`:
* On the cyclic cohomology side, `Φ₀(f, g, h) = f(0,0) g(0,0) h(0,0)` and
  `Φ₃(f, g, h) = f_y(0,0) g_y(0,0) h_y(0,0)` are both `G`-invariant cyclic 2-cocycles, while
  every `G`-invariant cyclic 1-cochain `ψ` satisfies `(b ψ)(1, 1, 1) = 0` (by antisymmetry) and
  `(b ψ)(y, y, y) = 3 ψ(y², y) = 3 (ψ(Dx, y) + ψ(x, Dy)) = 0` (by `G`-invariance). Hence
  `[Φ₀]` and `[Φ₃]` are linearly independent in `HC_G^2(A)`.
* On the de Rham side, `ker(dᵀ_2) = 0` (since `d : Ω¹(ℂ[x, y]) → Ω²(ℂ[x, y])` is surjective via
  polynomial integration in `x`) and `H₀^{dR,G}(A)` embeds injectively into `ℂ` via evaluation at
  `1` (any `G`-invariant 0-current `β` with `β(1) = 0` equals `dᵀ_1 ψ` for the `G`-invariant
  1-current `ψ(P dx + Q dy) = β(∫_x P(x, 0) + y Q(x, 0))`). Thus `DeRhamRHS act 2` embeds
  injectively into `ℂ`, so no `ℂ`-linear isomorphism `HC_G^2(A) ≃ₗ[ℂ] DeRhamRHS act 2` exists.
-/

namespace Mo157344Disproof

open OMA.S_mo_157344

private abbrev A2 : Type := PolyAlg 2

private noncomputable def X0 : A2 := MvPolynomial.X 0
private noncomputable def X1 : A2 := MvPolynomial.X 1

/-- The 1-dimensional Abelian Lie algebra over `ℂ` with zero Lie bracket. -/
private structure AbelianC where
  val : ℂ

private instance : AddCommGroup AbelianC where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  nsmul n a := ⟨(n : ℂ) * a.val⟩
  zsmul n a := ⟨(n : ℂ) * a.val⟩
  add_assoc a b c := congrArg AbelianC.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg AbelianC.mk (zero_add a.val)
  add_zero a := congrArg AbelianC.mk (add_zero a.val)
  add_comm a b := congrArg AbelianC.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg AbelianC.mk (neg_add_cancel a.val)
  nsmul_zero a := congrArg AbelianC.mk (by simp)
  nsmul_succ n a := congrArg AbelianC.mk (by
    change ((n + 1 : ℕ) : ℂ) * a.val = (n : ℂ) * a.val + a.val
    push_cast; ring)
  zsmul_zero' a := congrArg AbelianC.mk (by simp)
  zsmul_succ' n a := congrArg AbelianC.mk (by
    change ((Int.ofNat (n + 1) : ℤ) : ℂ) * a.val = ((Int.ofNat n : ℤ) : ℂ) * a.val + a.val
    simp [Int.ofNat_eq_natCast]; ring)
  zsmul_neg' n a := congrArg AbelianC.mk (by
    change ((Int.negSucc n : ℤ) : ℂ) * a.val = -(((n + 1 : ℕ) : ℂ) * a.val)
    push_cast; ring)

private instance : Bracket AbelianC AbelianC where
  bracket _ _ := ⟨0⟩

private instance : LieRing AbelianC where
  add_lie _ _ _ := (add_zero (⟨0⟩ : AbelianC)).symm
  lie_add _ _ _ := (add_zero (⟨0⟩ : AbelianC)).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero (⟨0⟩ : AbelianC)).symm

private instance : Module ℂ AbelianC where
  smul c a := ⟨c * a.val⟩
  one_smul a := congrArg AbelianC.mk (one_mul a.val)
  mul_smul c d a := congrArg AbelianC.mk (mul_assoc c d a.val)
  smul_zero c := congrArg AbelianC.mk (mul_zero c)
  smul_add c a b := congrArg AbelianC.mk (mul_add c a.val b.val)
  add_smul c d a := congrArg AbelianC.mk (add_mul c d a.val)
  zero_smul a := congrArg AbelianC.mk (zero_mul a.val)

private instance : LieAlgebra ℂ AbelianC where
  lie_smul c _ _ := congrArg AbelianC.mk (mul_zero c).symm

private instance : IsLieAbelian AbelianC where
  trivial _ _ := rfl

/-- The locally nilpotent derivation `D₀ = y² ∂_x` on `ℂ[x, y]`. -/
private noncomputable def D0 : Derivation ℂ A2 A2 :=
  (X1 ^ 2) • MvPolynomial.pderiv (0 : Fin 2)

/-- The action of `AbelianC` on `ℂ[x, y]` via `⟨c⟩ ↦ c • D₀`. -/
private noncomputable def act0 : AbelianC →ₗ[ℂ] Derivation ℂ A2 A2 where
  toFun a := a.val • D0
  map_add' a b := add_smul a.val b.val D0
  map_smul' c a := mul_smul c a.val D0

private lemma act0_apply (a : AbelianC) (f : A2) : act0 a f = a.val • D0 f := rfl

private lemma D0_apply (f : A2) : D0 f = X1 ^ 2 * MvPolynomial.pderiv (0 : Fin 2) f := rfl

private lemma D0_X0 : D0 X0 = X1 ^ 2 := by
  simp [D0_apply, X0]

private lemma D0_X1 : D0 X1 = 0 := by
  simp [D0_apply, X1]

private lemma act0_comm (a₁ a₂ : AbelianC) (f : A2) :
    act0 a₁ (act0 a₂ f) = act0 a₂ (act0 a₁ f) := by
  simp only [act0_apply, Derivation.map_smul]
  exact smul_comm a₂.val a₁.val (D0 (D0 f))

/-- Evaluation at the origin `(0, 0) ∈ ℂ²`. -/
private noncomputable def eval0 : A2 →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (0 : Fin 2 → ℂ)

private lemma eval0_X0 : eval0 X0 = 0 := by
  simp [eval0, X0]

private lemma eval0_X1 : eval0 X1 = 0 := by
  simp [eval0, X1]

private lemma eval0_D0 (f : A2) : eval0 (D0 f) = 0 := by
  simp [D0_apply, eval0_X1]

/-- The `y`-derivative at the origin, `f ↦ (∂f/∂y)(0, 0)`. -/
private noncomputable def coeffY : A2 →ₗ[ℂ] ℂ :=
  eval0.toLinearMap.comp (MvPolynomial.pderiv (1 : Fin 2)).toLinearMap

private lemma coeffY_apply (f : A2) :
    coeffY f = eval0 (MvPolynomial.pderiv (1 : Fin 2) f) := rfl

private lemma coeffY_one : coeffY 1 = 0 := by
  simp [coeffY_apply]

private lemma coeffY_X1 : coeffY X1 = 1 := by
  simp [coeffY_apply, X1]

private lemma coeffY_mul (f g : A2) :
    coeffY (f * g) = eval0 f * coeffY g + eval0 g * coeffY f := by
  simp only [coeffY_apply, Derivation.leibniz, map_add, map_mul, smul_eq_mul]

private lemma coeffY_D0 (f : A2) : coeffY (D0 f) = 0 := by
  rw [coeffY_apply, D0_apply, Derivation.leibniz]
  have hX1sq : MvPolynomial.pderiv (1 : Fin 2) (X1 ^ 2) = 2 * X1 := by
    rw [sq, Derivation.leibniz]
    simp [X1, two_mul]
  rw [hX1sq]
  simp [eval0_X1]

/-- First `G`-invariant cyclic 2-cocycle: `Φ₀(f, g, h) = f(0,0) g(0,0) h(0,0)`. -/
private noncomputable def Φ0 : RawCochain 2 2 :=
  fun a => eval0 (a 0) * eval0 (a 1) * eval0 (a 2)

/-- Second `G`-invariant cyclic 2-cocycle: `Φ₃(f, g, h) = f_y(0,0) g_y(0,0) h_y(0,0)`. -/
private noncomputable def Φ3 : RawCochain 2 2 :=
  fun a => coeffY (a 0) * coeffY (a 1) * coeffY (a 2)

private lemma isMultilinear_prod3 (L : A2 →ₗ[ℂ] ℂ) :
    IsMultilinear (n := 2) (k := 2) (fun a => L (a 0) * L (a 1) * L (a 2)) := by
  refine ⟨fun a i x y => ?_, fun a i c x => ?_⟩ <;> fin_cases i <;>
    simp [Function.update] <;> ring

private lemma isCyclic_prod3 (L : A2 →ₗ[ℂ] ℂ) :
    IsCyclic (n := 2) (k := 2) (fun a => L (a 0) * L (a 1) * L (a 2)) := by
  intro a
  change L (a (0 - 1)) * L (a (1 - 1)) * L (a (2 - 1)) =
    (-1 : ℂ) ^ 2 * (L (a 0) * L (a 1) * L (a 2))
  have h0 : (0 : Fin 3) - 1 = 2 := by decide
  have h1 : (1 : Fin 3) - 1 = 0 := by decide
  have h2 : (2 : Fin 3) - 1 = 1 := by decide
  rw [h0, h1, h2]
  ring

private lemma isGInv_prod3 (L : A2 →ₗ[ℂ] ℂ) (hLD : ∀ f, L (D0 f) = 0) :
    IsGInvCochain act0 (n := 2) (k := 2) (fun a => L (a 0) * L (a 1) * L (a 2)) := by
  intro c a
  rw [Fin.sum_univ_three]
  have hLc : ∀ f, L (act0 c f) = 0 := fun f => by
    rw [act0_apply, map_smul, hLD, smul_zero]
  simp [Function.update, hLc]

private lemma Φ0_mem_cocycle : Φ0 ∈ cyclicCocycleG act0 2 := by
  refine ⟨⟨isMultilinear_prod3 eval0.toLinearMap,
    isCyclic_prod3 eval0.toLinearMap,
    isGInv_prod3 eval0.toLinearMap eval0_D0⟩, ?_⟩
  change hochschildB 2 2 Φ0 = 0
  ext a
  change (∑ i : Fin 3, (-1 : ℂ) ^ (i : ℕ) * Φ0 (faceMap i a)) +
    (-1 : ℂ) ^ 3 * Φ0 (lastFaceMap a) = 0
  rw [Fin.sum_univ_three]
  simp [Φ0, faceMap, lastFaceMap, map_mul]
  ring

private lemma Φ3_mem_cocycle : Φ3 ∈ cyclicCocycleG act0 2 := by
  refine ⟨⟨isMultilinear_prod3 coeffY,
    isCyclic_prod3 coeffY,
    isGInv_prod3 coeffY coeffY_D0⟩, ?_⟩
  change hochschildB 2 2 Φ3 = 0
  ext a
  change (∑ i : Fin 3, (-1 : ℂ) ^ (i : ℕ) * Φ3 (faceMap i a)) +
    (-1 : ℂ) ^ 3 * Φ3 (lastFaceMap a) = 0
  rw [Fin.sum_univ_three]
  simp [Φ3, faceMap, lastFaceMap, coeffY_mul]
  ring

private lemma multilinear_zero_at {k : ℕ} {φ : RawCochain 2 k} (hml : IsMultilinear φ)
    (a : Fin (k + 1) → A2) (i : Fin (k + 1)) (h0 : a i = 0) : φ a = 0 := by
  have heq : Function.update a i ((0 : ℂ) • (0 : A2)) = a := by
    simp [Function.update_eq_self_iff, h0]
  rw [← heq, hml.2 a i 0 0, zero_mul]

private lemma coboundary_eval_ones {ψ : RawCochain 2 1} (hψ : ψ ∈ CyclicCochainG act0 1) :
    hochschildB 2 1 ψ ![1, 1, 1] = 0 := by
  have hcyc : ψ ![1, 1] = -ψ ![1, 1] := by
    have h := hψ.2.1 ![1, 1]
    have heq : (fun i : Fin 2 => (![1, 1] : Fin 2 → A2) (i - 1)) = ![1, 1] := by
      ext i; fin_cases i <;> rfl
    rw [heq] at h
    simpa using h
  have h11 : ψ ![1, 1] = 0 := by
    have h2 : (2 : ℂ) * ψ ![1, 1] = 0 := by linear_combination hcyc
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  change (∑ i : Fin 2, (-1 : ℂ) ^ (i : ℕ) * ψ (faceMap i ![1, 1, 1])) +
    (-1 : ℂ) ^ 2 * ψ (lastFaceMap ![1, 1, 1]) = 0
  rw [Fin.sum_univ_two]
  have hf0 : faceMap (0 : Fin 2) (![1, 1, 1] : Fin 3 → A2) = ![1, 1] := by
    ext j; fin_cases j <;> simp [faceMap]
  have hf1 : faceMap (1 : Fin 2) (![1, 1, 1] : Fin 3 → A2) = ![1, 1] := by
    ext j; fin_cases j <;> simp [faceMap]
  have hfl : lastFaceMap (![1, 1, 1] : Fin 3 → A2) = ![1, 1] := by
    ext j; fin_cases j <;> simp [lastFaceMap]
  rw [hf0, hf1, hfl, h11]
  ring

private lemma coboundary_eval_yyy {ψ : RawCochain 2 1} (hψ : ψ ∈ CyclicCochainG act0 1) :
    hochschildB 2 1 ψ ![X1, X1, X1] = 0 := by
  have hinv := hψ.2.2 (⟨1⟩ : AbelianC) ![X0, X1]
  rw [Fin.sum_univ_two] at hinv
  have hu0 : Function.update ![X0, X1] 0 (act0 ⟨1⟩ X0) = ![X1 ^ 2, X1] := by
    ext i; fin_cases i <;> simp [Function.update, act0_apply, D0_X0]
  have hu1 : Function.update ![X0, X1] 1 (act0 ⟨1⟩ X1) = ![X0, 0] := by
    ext i; fin_cases i <;> simp [Function.update, act0_apply, D0_X1]
  have hX00 : ψ ![X0, 0] = 0 :=
    multilinear_zero_at hψ.1 ![X0, 0] 1 rfl
  have hsq1 : ψ ![X1 ^ 2, X1] = 0 := by
    simpa [hu0, hu1, hX00] using hinv
  have h1sq : ψ ![X1, X1 ^ 2] = 0 := by
    have h := hψ.2.1 ![X1 ^ 2, X1]
    have heq : (fun i : Fin 2 => (![X1 ^ 2, X1] : Fin 2 → A2) (i - 1)) = ![X1, X1 ^ 2] := by
      ext i; fin_cases i <;> rfl
    rw [heq, hsq1] at h
    simpa using h
  change (∑ i : Fin 2, (-1 : ℂ) ^ (i : ℕ) * ψ (faceMap i ![X1, X1, X1])) +
    (-1 : ℂ) ^ 2 * ψ (lastFaceMap ![X1, X1, X1]) = 0
  rw [Fin.sum_univ_two]
  have hf0 : faceMap (0 : Fin 2) ![X1, X1, X1] = ![X1 ^ 2, X1] := by
    ext j; fin_cases j <;> simp [faceMap, sq]
  have hf1 : faceMap (1 : Fin 2) ![X1, X1, X1] = ![X1, X1 ^ 2] := by
    ext j; fin_cases j <;> simp [faceMap, sq]
  have hfl : lastFaceMap ![X1, X1, X1] = ![X1 ^ 2, X1] := by
    ext j; fin_cases j <;> simp [lastFaceMap, sq]
  rw [hf0, hf1, hfl, hsq1, h1sq]
  ring

/-- Linear probe `HC_G^2(ℂ[x, y]) →ₗ[ℂ] ℂ × ℂ` evaluating at `(1, 1, 1)` and `(y, y, y)`. -/
private noncomputable def probeRaw : cyclicCocycleG act0 2 →ₗ[ℂ] ℂ × ℂ where
  toFun φ := (φ.1 ![1, 1, 1], φ.1 ![X1, X1, X1])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def probe : HC_G act0 2 →ₗ[ℂ] ℂ × ℂ :=
  Submodule.liftQ _ probeRaw (by
    intro φ hφ
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hφ
    rcases hφ with ⟨ψ, hψ, hEq⟩
    rw [LinearMap.mem_ker]
    ext
    · change φ.1 ![1, 1, 1] = 0
      rw [← hEq]
      exact coboundary_eval_ones hψ
    · change φ.1 ![X1, X1, X1] = 0
      rw [← hEq]
      exact coboundary_eval_yyy hψ)

private noncomputable def class0 : HC_G act0 2 :=
  Submodule.Quotient.mk ⟨Φ0, Φ0_mem_cocycle⟩

private noncomputable def class3 : HC_G act0 2 :=
  Submodule.Quotient.mk ⟨Φ3, Φ3_mem_cocycle⟩

private lemma probe_class0 : probe class0 = (1, 0) := by
  ext
  · change Φ0 ![1, 1, 1] = 1
    simp [Φ0]
  · change Φ0 ![X1, X1, X1] = 0
    simp [Φ0, eval0_X1]

private lemma probe_class3 : probe class3 = (0, 1) := by
  ext
  · change Φ3 ![1, 1, 1] = 0
    simp [Φ3, coeffY_one]
  · change Φ3 ![X1, X1, X1] = 1
    simp [Φ3, coeffY_X1]

/-! ### De Rham side: `ker(dᵀ_2) = 0` and `H₀^{dR,G}(A)` embeds into `ℂ` -/

/-- Formal polynomial integration in the first variable `x`. -/
private noncomputable def intX : A2 →ₗ[ℂ] A2 where
  toFun f :=
    ∑ m ∈ f.support,
      MvPolynomial.monomial (m + Finsupp.single (0 : Fin 2) (1 : ℕ))
        (MvPolynomial.coeff m f * (m 0 + 1 : ℂ)⁻¹)
  map_add' f g := by
    have hsub : ∀ (h : A2) (s : Finset (Fin 2 →₀ ℕ)), h.support ⊆ s →
        (∑ m ∈ h.support,
          MvPolynomial.monomial (m + Finsupp.single (0 : Fin 2) (1 : ℕ))
            (MvPolynomial.coeff m h * (m 0 + 1 : ℂ)⁻¹)) =
        (∑ m ∈ s,
          MvPolynomial.monomial (m + Finsupp.single (0 : Fin 2) (1 : ℕ))
            (MvPolynomial.coeff m h * (m 0 + 1 : ℂ)⁻¹)) := by
      intro h s hs
      apply Finset.sum_subset hs
      intro m _ hm
      have h0 : MvPolynomial.coeff m h = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [h0]
    let s := f.support ∪ g.support
    rw [hsub (f + g) s MvPolynomial.support_add, hsub f s Finset.subset_union_left,
      hsub g s Finset.subset_union_right, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.coeff_add, add_mul, map_add]
  map_smul' r f := by
    change (∑ m ∈ (r • f).support, _) = r • (∑ m ∈ f.support, _)
    have hsub : (r • f).support ⊆ f.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0
      apply hm
      simp [MvPolynomial.coeff_smul, h0]
    rw [Finset.sum_subset hsub (by
      intro m _ hm
      have h0 : MvPolynomial.coeff m (r • f) = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [h0])]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_assoc]

private lemma intX_monomial (m : Fin 2 →₀ ℕ) (c : ℂ) :
    intX (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m + Finsupp.single (0 : Fin 2) (1 : ℕ)) (c * (m 0 + 1 : ℂ)⁻¹) := by
  by_cases hc : c = 0
  · subst hc; simp
  · change (∑ k ∈ (MvPolynomial.monomial m c).support, _) = _
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma pderiv_zero_intX (f : A2) :
    MvPolynomial.pderiv (0 : Fin 2) (intX f) = f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [intX_monomial, MvPolynomial.pderiv_monomial]
    have hne : (m 0 + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m 0)
    have hsub : m + Finsupp.single 0 1 - Finsupp.single 0 1 = m := add_tsub_cancel_right m _
    simp [Finsupp.add_apply, hsub, mul_assoc, inv_mul_cancel₀ hne]
  | add p q hp hq =>
    simp [map_add, hp, hq]

private lemma altProj_two_eq (ω : FormSpace 2 2) :
    (altProj 2 2 ω ![0, 0] = 0) ∧
    (altProj 2 2 ω ![1, 1] = 0) ∧
    (altProj 2 2 ω ![1, 0] = -altProj 2 2 ω ![0, 1]) := by
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) = -1 := by decide
  have hform : ∀ v : Fin 2 → Fin 2,
      altProj 2 2 ω v = ((2 : ℂ)⁻¹) • (ω v - ω (v ∘ Equiv.swap 0 1)) := by
    intro v
    change ((Nat.factorial 2 : ℂ)⁻¹) •
      (∑ σ : Equiv.Perm (Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℂ) • ω (v ∘ σ)) = _
    rw [hcard, Finset.sum_pair hne, Equiv.Perm.sign_one, hsign]
    norm_num [sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hform]
    have : (![0, 0] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![0, 0] := by
      ext i; fin_cases i <;> rfl
    rw [this, sub_self, smul_zero]
  · rw [hform]
    have : (![1, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 1] := by
      ext i; fin_cases i <;> rfl
    rw [this, sub_self, smul_zero]
  · rw [hform ![1, 0], hform ![0, 1]]
    have h1 : (![1, 0] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![0, 1] := by
      ext i; fin_cases i <;> rfl
    have h2 : (![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 0] := by
      ext i; fin_cases i <;> rfl
    rw [h1, h2, ← smul_neg, neg_sub]

private lemma kerDTransposeG_two_eq_zero (α : kerDTransposeG act0 2) : α = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro ω
  change α.1 ω = 0
  have hαCurr : α.1 ∈ CurrentG act0 2 := α.2.1
  have hαKer : dTranspose 2 1 α.1 = 0 := by
    simpa [LinearMap.mem_ker] using α.2.2
  rw [← hαCurr.1 ω]
  let h : A2 := altProj 2 2 ω ![0, 1]
  let η : FormSpace 2 1 := fun v => if v 0 = 1 then intX h else 0
  have hd : dForm 2 1 η = altProj 2 2 ω := by
    obtain ⟨h00, h11, h10⟩ := altProj_two_eq ω
    have hpt : ∀ a b : Fin 2, dForm 2 1 η ![a, b] = altProj 2 2 ω ![a, b] := by
      intro a b
      change (∑ i : Fin 2, (-1 : ℂ) ^ (i : ℕ) •
        MvPolynomial.pderiv ((![a, b] : Fin 2 → Fin 2) i)
          (η ((![a, b] : Fin 2 → Fin 2) ∘ i.succAbove))) = altProj 2 2 ω ![a, b]
      rw [Fin.sum_univ_two]
      fin_cases a <;> fin_cases b
      · simp [η, h00]
      · simp [η, h, pderiv_zero_intX]
      · simp [η, h10, h, pderiv_zero_intX]
      · simp [η, h11]
    funext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    exact hpt (v 0) (v 1)
  rw [← hd]
  exact congrArg (fun f => f η) hαKer

/-- Setting `y = 0` in `ℂ[x, y]`, mapping `f(x, y) ↦ f(x, 0)`. -/
private noncomputable def evalY0 : A2 →ₐ[ℂ] A2 :=
  MvPolynomial.aeval ![X0, (0 : A2)]

private lemma evalY0_X0 : evalY0 X0 = X0 := by
  simp [evalY0, X0]

private lemma evalY0_X1 : evalY0 X1 = 0 := by
  simp [evalY0, X1]

private lemma evalY0_monomial (m : Fin 2 →₀ ℕ) (c : ℂ) :
    evalY0 (MvPolynomial.monomial m c) =
      if m 1 = 0 then MvPolynomial.monomial m c else 0 := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two, map_mul, map_pow, map_pow]
  have hC : evalY0 (MvPolynomial.C c) = MvPolynomial.C c := by
    simp [evalY0]
  rw [hC]
  change MvPolynomial.C c * (evalY0 X0 ^ m 0 * evalY0 X1 ^ m 1) = _
  rw [evalY0_X0, evalY0_X1]
  split_ifs with h1
  · simp [X0, h1]
  · rw [zero_pow h1, mul_zero, mul_zero]

private lemma altProj_one_id (ω : FormSpace 2 1) : altProj 2 1 ω = ω := by
  funext v
  change ((Nat.factorial 1 : ℂ)⁻¹) •
    (∑ σ : Equiv.Perm (Fin 1), ((Equiv.Perm.sign σ : ℤ) : ℂ) • ω (v ∘ σ)) = ω v
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
  rw [hcard, Finset.sum_singleton, Equiv.Perm.sign_one]
  norm_num

/-- Explicit `G`-invariant 1-current primitive for any `G`-invariant 0-current `β` with `β(1)=0`. -/
private noncomputable def primCurrent (β : RawCurrent 2 0) : RawCurrent 2 1 where
  toFun ω :=
    β (fun _ => intX (evalY0 (ω ![0])) + X1 * evalY0 (ω ![1]))
  map_add' ω₁ ω₂ := by
    have hfun :
        (fun _ : Fin 0 → Fin 2 =>
          intX (evalY0 ((ω₁ + ω₂) ![0])) + X1 * evalY0 ((ω₁ + ω₂) ![1])) =
        (fun _ => intX (evalY0 (ω₁ ![0])) + X1 * evalY0 (ω₁ ![1])) +
        (fun _ => intX (evalY0 (ω₂ ![0])) + X1 * evalY0 (ω₂ ![1])) := by
      funext _; simp [Pi.add_apply, map_add, mul_add]; ring
    rw [hfun, map_add]
  map_smul' c ω := by
    have hfun :
        (fun _ : Fin 0 → Fin 2 =>
          intX (evalY0 ((c • ω) ![0])) + X1 * evalY0 ((c • ω) ![1])) =
        c • (fun _ => intX (evalY0 (ω ![0])) + X1 * evalY0 (ω ![1])) := by
      funext _; simp [Pi.smul_apply, map_smul, smul_add]
    rw [hfun, map_smul]; rfl

private lemma primCurrent_mem_CurrentG (β : RawCurrent 2 0) :
    primCurrent β ∈ CurrentG act0 1 := by
  refine ⟨fun ω => by rw [altProj_one_id], fun c ω => ?_⟩
  have h0 : evalY0 (lieDerivForm 2 1 (act0 c) ω ![0]) = 0 := by
    simp only [lieDerivForm, Fin.sum_univ_one, Fin.sum_univ_two, act0_apply, D0_apply]
    have hp0 : MvPolynomial.pderiv (0 : Fin 2) (X1 ^ 2) = 0 := by
      rw [sq, Derivation.leibniz]
      simp [X1]
    simp [hp0, evalY0_X1]
  have h1 : evalY0 (lieDerivForm 2 1 (act0 c) ω ![1]) = 0 := by
    simp only [lieDerivForm, Fin.sum_univ_one, Fin.sum_univ_two, act0_apply, D0_apply]
    have hp1 : MvPolynomial.pderiv (1 : Fin 2) (X1 ^ 2) = 2 * X1 := by
      rw [sq, Derivation.leibniz]
      simp [X1, two_mul]
    simp [hp1, evalY0_X1]
  change β (fun _ => intX (evalY0 (lieDerivForm 2 1 (act0 c) ω ![0])) +
    X1 * evalY0 (lieDerivForm 2 1 (act0 c) ω ![1])) = 0
  rw [h0, h1, map_zero, mul_zero, add_zero]
  exact map_zero β

private lemma dTranspose_primCurrent {β : RawCurrent 2 0}
    (hβ : β ∈ CurrentG act0 0) (hβ1 : β (fun _ => 1) = 0) :
    dTranspose 2 0 (primCurrent β) = β := by
  have hβD : ∀ g : A2, β (fun _ => X1 ^ 2 * g) = 0 := by
    intro g
    have h := hβ.2 (⟨1⟩ : AbelianC) (fun _ => intX g)
    have hlie : lieDerivForm 2 0 (act0 ⟨1⟩) (fun _ => intX g) = (fun _ => X1 ^ 2 * g) := by
      funext _
      simp [lieDerivForm, act0_apply, D0_apply, pderiv_zero_intX]
    simpa [hlie] using h
  apply LinearMap.ext
  intro ω
  have hω : ω = fun _ => ω Fin.elim0 := by
    funext v; exact congrArg ω (Subsingleton.elim v Fin.elim0)
  rw [hω]
  set f : A2 := ω Fin.elim0
  change primCurrent β (dForm 2 0 (fun _ => f)) = β (fun _ => f)
  have hd0 : dForm 2 0 (fun _ => f) ![0] = MvPolynomial.pderiv (0 : Fin 2) f := by
    simp [dForm]
  have hd1 : dForm 2 0 (fun _ => f) ![1] = MvPolynomial.pderiv (1 : Fin 2) f := by
    simp [dForm]
  change β (fun _ => intX (evalY0 (dForm 2 0 (fun _ => f) ![0])) +
    X1 * evalY0 (dForm 2 0 (fun _ => f) ![1])) = β (fun _ => f)
  rw [hd0, hd1]
  have hX1_mono : X1 = MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℂ) := by
    rw [MvPolynomial.monomial_eq]
    simp [X1]
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    have hdecomp : ∃ g : A2,
        MvPolynomial.monomial m c =
          (if m = 0 then c • (1 : A2) else 0) +
          (intX (evalY0 (MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.monomial m c))) +
            X1 * evalY0 (MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.monomial m c))) +
          X1 ^ 2 * g := by
      by_cases hm1 : m 1 = 0
      · by_cases hm0 : m 0 = 0
        · have hm : m = 0 := by
            ext i; fin_cases i <;> simp [hm0, hm1]
          refine ⟨0, ?_⟩
          rw [hm, if_pos rfl]
          simp only [MvPolynomial.monomial_zero', map_zero, mul_zero, add_zero,
            MvPolynomial.pderiv_C]
          rw [Algebra.smul_def, mul_one]
          rfl
        · have hmne : m ≠ 0 := fun h => hm0 (by simp [h])
          refine ⟨0, ?_⟩
          rw [if_neg hmne, zero_add, mul_zero, add_zero]
          have hp1 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.monomial m c) = 0 := by
            rw [MvPolynomial.pderiv_monomial, hm1]; simp
          rw [hp1, map_zero, mul_zero, add_zero, MvPolynomial.pderiv_monomial, evalY0_monomial]
          have hsub1 : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = 0 := by
            simp [hm1]
          rw [if_pos hsub1, intX_monomial]
          have hsub0 : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 + 1 = m 0 := by
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          have hadd : m - Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single 0 1 = m := by
            ext i
            match i with
            | 0 => simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            | 1 => simp
          have hne0 : (m 0 : ℂ) ≠ 0 := by exact_mod_cast hm0
          rw [hadd, show ((m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 + 1 : ℂ) = (m 0 : ℂ) by
            exact_mod_cast hsub0]
          refine congrArg (MvPolynomial.monomial m) ?_
          field_simp [hne0]
      · by_cases hm11 : m 1 = 1
        · have hmne : m ≠ 0 := fun h => hm1 (by simp [h])
          refine ⟨0, ?_⟩
          rw [if_neg hmne, zero_add, mul_zero, add_zero]
          have hp0 : evalY0 (MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.monomial m c)) = 0 := by
            rw [MvPolynomial.pderiv_monomial, evalY0_monomial]
            have hsub1 : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 ≠ 0 := by
              simp [hm11]
            rw [if_neg hsub1]
          rw [hp0, map_zero, zero_add, MvPolynomial.pderiv_monomial, evalY0_monomial]
          have hsub1 : (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = 0 := by
            simp [hm11]
          rw [if_pos hsub1, hm11]
          simp only [Nat.cast_one, mul_one]
          rw [hX1_mono, MvPolynomial.monomial_mul, one_mul]
          have hadd : Finsupp.single (1 : Fin 2) (1 : ℕ) + (m - Finsupp.single 1 1) = m := by
            ext i; fin_cases i
            · simp
            · simp [hm11]
          rw [hadd]
        · have hmne : m ≠ 0 := fun h => hm1 (by simp [h])
          refine ⟨MvPolynomial.monomial (m - Finsupp.single (1 : Fin 2) (2 : ℕ)) c, ?_⟩
          rw [if_neg hmne, zero_add]
          have hp0 : evalY0 (MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.monomial m c)) = 0 := by
            rw [MvPolynomial.pderiv_monomial, evalY0_monomial]
            have : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 ≠ 0 := by
              simp; omega
            rw [if_neg this]
          have hp1 : evalY0 (MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.monomial m c)) = 0 := by
            rw [MvPolynomial.pderiv_monomial, evalY0_monomial]
            have : (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 ≠ 0 := by
              simp; omega
            rw [if_neg this]
          rw [hp0, hp1, map_zero, mul_zero, add_zero, zero_add]
          rw [hX1_mono, sq, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]
          refine congrArg (fun k => MvPolynomial.monomial k c) ?_
          ext i; fin_cases i
          · simp
          · simp; omega
    rcases hdecomp with ⟨g, hg⟩
    have hconst : β (fun _ => if m = 0 then c • (1 : A2) else 0) = 0 := by
      split_ifs
      · change β (c • fun _ => (1 : A2)) = 0
        rw [map_smul, hβ1, smul_zero]
      · exact map_zero β
    have hsum :
        (fun _ : Fin 0 → Fin 2 => MvPolynomial.monomial m c) =
        (fun _ => if m = 0 then c • (1 : A2) else 0) +
        (fun _ => intX (evalY0 (MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.monomial m c))) +
          X1 * evalY0 (MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.monomial m c))) +
        (fun _ => X1 ^ 2 * g) := by
      funext _; exact hg
    rw [hsum, map_add, map_add, hconst, hβD g, zero_add, add_zero]
  | add p q hp hq =>
    have hL :
        (fun _ : Fin 0 → Fin 2 =>
          intX (evalY0 (MvPolynomial.pderiv (0 : Fin 2) (p + q))) +
            X1 * evalY0 (MvPolynomial.pderiv (1 : Fin 2) (p + q))) =
        (fun _ => intX (evalY0 (MvPolynomial.pderiv (0 : Fin 2) p)) +
            X1 * evalY0 (MvPolynomial.pderiv (1 : Fin 2) p)) +
        (fun _ => intX (evalY0 (MvPolynomial.pderiv (0 : Fin 2) q)) +
            X1 * evalY0 (MvPolynomial.pderiv (1 : Fin 2) q)) := by
      funext _; simp [map_add, mul_add]; ring
    have hR : (fun _ : Fin 0 → Fin 2 => p + q) = (fun _ => p) + (fun _ => q) := rfl
    rw [hL, hR, map_add, map_add, hp, hq]

/-- Evaluation at `1` on `H₀^{dR,G}(ℂ[x, y])`. -/
private noncomputable def evalHdR0Raw : kerDTransposeG act0 0 →ₗ[ℂ] ℂ where
  toFun β := β.1 (fun _ => 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def evalHdR0 : HdR_G act0 0 →ₗ[ℂ] ℂ :=
  Submodule.liftQ _ evalHdR0Raw (by
    intro β hβ
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hβ
    rcases hβ with ⟨ψ, _, hEq⟩
    rw [LinearMap.mem_ker]
    change β.1 (fun _ => 1) = 0
    rw [← hEq]
    change ψ (dForm 2 0 (fun _ => 1)) = 0
    have hd : dForm 2 0 (fun _ => 1) = 0 := by
      funext v; simp [dForm]
    rw [hd, map_zero])

private lemma evalHdR0_injective : Function.Injective evalHdR0 := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H β =>
    have hβ1 : β.1 (fun _ => 1) = 0 := by
      simpa [LinearMap.mem_ker, evalHdR0, evalHdR0Raw] using hq
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
    exact ⟨primCurrent β.1, primCurrent_mem_CurrentG β.1, dTranspose_primCurrent β.2 hβ1⟩

/-- Injective linear map `DeRhamRHS act0 2 →ₗ[ℂ] ℂ`. -/
private noncomputable def evalRHS : DeRhamRHS act0 2 →ₗ[ℂ] ℂ where
  toFun p := evalHdR0 (p.2 ⟨0, by decide⟩)
  map_add' p q := map_add evalHdR0 _ _
  map_smul' c p := map_smul evalHdR0 c _

private lemma evalRHS_injective : Function.Injective evalRHS := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rcases p with ⟨α, f⟩
  apply Prod.ext
  · exact kerDTransposeG_two_eq_zero α
  · funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    exact evalHdR0_injective (by simpa [evalRHS] using hp)

end Mo157344Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157344.main) := by
  intro hmain
  obtain ⟨e⟩ := hmain 2 Mo157344Disproof.AbelianC
    Mo157344Disproof.act0 Mo157344Disproof.act0_comm 2
  let f : OMA.S_mo_157344.HC_G Mo157344Disproof.act0 2 →ₗ[ℂ] ℂ :=
    Mo157344Disproof.evalRHS.comp e.toLinearMap
  have hf_inj : Function.Injective f :=
    Mo157344Disproof.evalRHS_injective.comp e.injective
  let z0 : ℂ := f Mo157344Disproof.class0
  let z3 : ℂ := f Mo157344Disproof.class3
  by_cases hz : z0 = 0 ∧ z3 = 0
  · have h0 : Mo157344Disproof.class0 = 0 := hf_inj (by rw [map_zero]; exact hz.1)
    have hp := congrArg Mo157344Disproof.probe h0
    rw [Mo157344Disproof.probe_class0, map_zero] at hp
    have h10 : (1 : ℂ) = 0 := congrArg Prod.fst hp
    exact one_ne_zero h10
  · let u := z3 • Mo157344Disproof.class0 - z0 • Mo157344Disproof.class3
    have hfu : f u = 0 := by
      simp [u, z0, z3, map_sub, map_smul, smul_eq_mul]
      ring
    have hu0 : u = 0 := hf_inj (by rw [map_zero]; exact hfu)
    have hpu := congrArg Mo157344Disproof.probe hu0
    simp only [u, map_sub, map_smul, map_zero,
      Mo157344Disproof.probe_class0, Mo157344Disproof.probe_class3] at hpu
    have hfst : z3 = 0 := by
      have := congrArg Prod.fst hpu
      simpa using this
    have hsnd : z0 = 0 := by
      have := congrArg Prod.snd hpu
      simpa using this
    exact hz ⟨hsnd, hfst⟩
