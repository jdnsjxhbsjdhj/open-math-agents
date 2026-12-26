import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduce the upper bound for `3`-subgroups of `S_m` (with quadratic exponent `m^2 / 16`)
to three modular components via the Sylow wreath decomposition `W(m) = (ZMod 3)^(m/3) \rtimes Q_(m/3)`:
* `H1`: Orbit-stratified counting, generation, and element-movement bounds for `3`-subgroups `J <= Q`.
* `H2`: Central-element fiber bound (Bound 1) for extensions of `J` by `(ZMod 3)^t`.
* `H3`: General-element fiber bound (Bound 2) for extensions of `J` by `(ZMod 3)^t`.
-/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1_H2_R1_H2_R1

open Finset

/-- Orbit-stratified counting, generation, and element-movement properties of `3`-subgroups `J <= Q`. -/
def H1 : Prop :=
  ∀ (t : ℕ) (Q : Sylow 3 (Equiv.Perm (Fin t))) (S₁ S₂ : Finset (Fin t)) (d₁ : ℕ),
    Disjoint S₁ S₂ →
    let JProp (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t)))) : Prop :=
      (∀ x : Fin t, x ∈ S₁ ↔ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x) = 3) ∧
      (∀ x : Fin t, x ∈ S₂ ↔ 9 ≤ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x)) ∧
      Nat.card {g : J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype // ∀ x ∈ S₂, g.1 x = x} = 3 ^ d₁
    Nonempty {J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))) // JProp J} →
    3 ∣ S₁.card ∧ 3 ∣ S₂.card ∧ d₁ ≤ S₁.card / 3 ∧
    (Nat.card {J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))) // JProp J} : ℝ) ≤
      (Nat.factorial t : ℝ) *
        (2 * (3 : ℝ) ^ (d₁ * (S₁.card / 3 - d₁) + (S₁.card / 3 - d₁) * (2 * (S₂.card / 9)))) *
        (Nat.card {P : Subgroup (Equiv.Perm (Fin S₂.card)) // IsPGroup 3 P} : ℝ) ∧
    ∀ J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))), JProp J →
      (∃ gen : Fin (d₁ + 2 * (S₂.card / 9)) → (Q : Subgroup (Equiv.Perm (Fin t))),
        Subgroup.closure (Set.range gen) = J) ∧
      (∃ (z : (Q : Subgroup (Equiv.Perm (Fin t)))) (r : ℕ),
        z ∈ J ∧ (∀ g ∈ J, z * g = g * z) ∧ z.1 ^ 3 = 1 ∧
        (Finset.univ.filter (fun x : Fin t => z.1 x ≠ x)).card = 3 * r ∧
        2 * d₁ ≤ 3 * r) ∧
      (∃ (g : (Q : Subgroup (Equiv.Perm (Fin t)))) (M : ℕ),
        g ∈ J ∧ (Finset.univ.filter (fun x : Fin t => g.1 x ≠ x)).card = M ∧
        6 * S₁.card + 8 * S₂.card ≤ 9 * M)

/-- Central-element fiber bound (Bound 1) for wreath extensions of `J <= Q` by `(ZMod 3)^t`. -/
def H2 : Prop :=
  ∀ (t : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) (G : Type) [Group G] [Finite G]
    (π : G →* Q) (eB : Multiplicative (Fin t → ZMod 3) →* G),
    Function.Injective eB → eB.range = π.ker →
    (∀ (x : G) (v : Fin t → ZMod 3),
      x * eB (Multiplicative.ofAdd v) * x⁻¹ =
        eB (Multiplicative.ofAdd (fun i => v ((π x).1⁻¹ i)))) →
    ∀ (J : Subgroup Q) (d : ℕ) (gen : Fin d → Q), Subgroup.closure (Set.range gen) = J →
    ∀ (z : Q) (r : ℕ), z ∈ J → (∀ g ∈ J, z * g = g * z) → z.1 ^ 3 = 1 →
    (Finset.univ.filter (fun x : Fin t => z.1 x ≠ x)).card = 3 * r →
    (Nat.card {H : Subgroup G // H.map π = J} : ℝ) ≤
      (8 * (6 : ℝ) ^ t) *
        (3 : ℝ) ^ (((r : ℝ) + (d : ℝ)) ^ 2 / 4 + (r : ℝ) ^ 2 / 4 +
          ((t : ℝ) - 2 * (r : ℝ) + (d : ℝ)) ^ 2 / 4)

/-- General-element fiber bound (Bound 2) for wreath extensions of `J <= Q` by `(ZMod 3)^t`. -/
def H3 : Prop :=
  ∀ (t : ℕ), 1 ≤ t → ∀ (Q : Subgroup (Equiv.Perm (Fin t))) (G : Type) [Group G] [Finite G]
    (π : G →* Q) (eB : Multiplicative (Fin t → ZMod 3) →* G),
    Function.Injective eB → eB.range = π.ker →
    (∀ (x : G) (v : Fin t → ZMod 3),
      x * eB (Multiplicative.ofAdd v) * x⁻¹ =
        eB (Multiplicative.ofAdd (fun i => v ((π x).1⁻¹ i)))) →
    ∀ (J : Subgroup Q), IsPGroup 3 J →
    ∀ (d : ℕ) (gen : Fin d → Q), Subgroup.closure (Set.range gen) = J →
    ∀ (g : Q) (M : ℕ), g ∈ J →
    (Finset.univ.filter (fun x : Fin t => g.1 x ≠ x)).card = M →
    (Nat.card {H : Subgroup G // H.map π = J} : ℝ) ≤
      (4 : ℝ) ^ t *
        (3 : ℝ) ^ (((t : ℝ) - 2 / 3 * (M : ℝ) + (d : ℝ)) ^ 2 / 4 +
          2 * ((M : ℝ) / 3 + (d : ℝ)) ^ 2 / 4)

namespace WreathHelpers

private structure Semi (t : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) where
  v : Fin t → ZMod 3
  σ : Q

private instance (t : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) : Group (Semi t Q) where
  mul x y := ⟨fun i => x.v i + y.v (x.σ.1⁻¹ i), x.σ * y.σ⟩
  one := ⟨0, 1⟩
  inv x := ⟨fun i => -(x.v (x.σ.1 i)), x.σ⁻¹⟩
  mul_assoc x y z := by
    cases x with | mk xv xσ =>
    cases y with | mk yv yσ =>
    cases z with | mk zv zσ =>
    apply Semi.mk.injEq .. |>.mpr
    refine ⟨funext fun i => ?_, mul_assoc _ _ _⟩
    change (xv i + yv (xσ.1⁻¹ i)) + zv ((xσ * yσ).1⁻¹ i) =
      xv i + (yv (xσ.1⁻¹ i) + zv (yσ.1⁻¹ (xσ.1⁻¹ i)))
    simp only [Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.mul_apply, add_assoc]
  one_mul x := by
    cases x with | mk xv xσ =>
    apply Semi.mk.injEq .. |>.mpr
    refine ⟨funext fun i => ?_, one_mul _⟩
    change (0 : ZMod 3) + xv ((1 : Equiv.Perm (Fin t))⁻¹ i) = xv i
    simp only [inv_one, Equiv.Perm.one_apply, zero_add]
  mul_one x := by
    cases x with | mk xv xσ =>
    apply Semi.mk.injEq .. |>.mpr
    refine ⟨funext fun i => ?_, mul_one _⟩
    change xv i + (0 : ZMod 3) = xv i
    simp only [add_zero]
  inv_mul_cancel x := by
    cases x with | mk xv xσ =>
    apply Semi.mk.injEq .. |>.mpr
    refine ⟨funext fun i => ?_, inv_mul_cancel _⟩
    change -(xv (xσ.1 i)) + xv ((xσ⁻¹).1⁻¹ i) = (0 : ZMod 3)
    simp only [Subgroup.coe_inv, inv_inv, neg_add_cancel]

private instance (t : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) : Finite (Semi t Q) :=
  Finite.of_equiv ((Fin t → ZMod 3) × Q)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.v, x.σ)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private def semiProj (t : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) : Semi t Q →* Q where
  toFun x := x.σ
  map_one' := rfl
  map_mul' _ _ := rfl

private def semiBaseEmb (t : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) :
    Multiplicative (Fin t → ZMod 3) →* Semi t Q where
  toFun x := ⟨Multiplicative.toAdd x, 1⟩
  map_one' := rfl
  map_mul' x y := by
    apply Semi.mk.injEq .. |>.mpr
    refine ⟨funext fun i => ?_, (mul_one _).symm⟩
    change Multiplicative.toAdd x i + Multiplicative.toAdd y i =
      Multiplicative.toAdd x i + Multiplicative.toAdd y ((1 : Equiv.Perm (Fin t))⁻¹ i)
    simp

private theorem semiBaseEmb_inj (t : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) :
    Function.Injective (semiBaseEmb t Q) := fun _ _ h =>
  Multiplicative.toAdd.injective (Semi.mk.injEq .. |>.mp h).1

private theorem semiBaseEmb_range (t : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) :
    (semiBaseEmb t Q).range = (semiProj t Q).ker := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩; rfl
  · intro hx
    refine ⟨Multiplicative.ofAdd x.v, ?_⟩
    cases x with | mk v σ =>
    exact Semi.mk.injEq .. |>.mpr ⟨rfl, hx.symm⟩

private theorem semiBaseEmb_conj (t : ℕ) (Q : Subgroup (Equiv.Perm (Fin t)))
    (x : Semi t Q) (v : Fin t → ZMod 3) :
    x * semiBaseEmb t Q (Multiplicative.ofAdd v) * x⁻¹ =
      semiBaseEmb t Q (Multiplicative.ofAdd (fun i => v ((semiProj t Q x).1⁻¹ i))) := by
  apply Semi.mk.injEq .. |>.mpr
  refine ⟨funext fun i => ?_, by change x.σ * 1 * x.σ⁻¹ = 1; group⟩
  change (x.v i + v (x.σ.1⁻¹ i)) + -(x.v (x.σ.1 ((x.σ * 1).1⁻¹ i))) = v (x.σ.1⁻¹ i)
  have h1 : x.σ.1 ((x.σ * 1).1⁻¹ i) = i := by rw [mul_one]; exact x.σ.1.apply_symm_apply i
  rw [h1]; ring

private def semiToPermAux (t r : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) :
    Semi t Q →* Equiv.Perm ((Fin t × ZMod 3) ⊕ Fin r) where
  toFun x :=
    { toFun := Sum.map (fun p => (x.σ.1 p.1, p.2 + x.v (x.σ.1 p.1))) id
      invFun := Sum.map (fun p => (x.σ.1⁻¹ p.1, p.2 - x.v p.1)) id
      left_inv := fun s => by cases s with | inl p => simp | inr y => rfl
      right_inv := fun s => by cases s with | inl p => simp | inr y => rfl }
  map_one' := by
    ext s
    cases s with
    | inl p =>
      change Sum.inl ((1 : Equiv.Perm (Fin t)) p.1, p.2 + (0 : ZMod 3)) = Sum.inl p
      simp
    | inr y => rfl
  map_mul' x y := by
    ext s
    cases s with
    | inl p =>
      change Sum.inl ((x.σ.1 * y.σ.1) p.1, p.2 + (x.v ((x.σ.1 * y.σ.1) p.1) +
        y.v (x.σ.1⁻¹ ((x.σ.1 * y.σ.1) p.1)))) =
        Sum.inl (x.σ.1 (y.σ.1 p.1), (p.2 + y.v (y.σ.1 p.1)) + x.v (x.σ.1 (y.σ.1 p.1)))
      simp only [Equiv.Perm.mul_apply]
      have hinv : x.σ.1⁻¹ (x.σ.1 (y.σ.1 p.1)) = y.σ.1 p.1 := x.σ.1.symm_apply_apply (y.σ.1 p.1)
      rw [hinv]
      congr 1; ext <;> [rfl; ring]
    | inr y => rfl

private theorem semiToPermAux_injective (t r : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) :
    Function.Injective (semiToPermAux t r Q) := by
  intro x y h
  have hσ : x.σ = y.σ := by
    apply Subtype.ext
    ext i
    have h0 := congrFun (congrArg DFunLike.coe h) (Sum.inl (i, (0 : ZMod 3)))
    exact congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h0)).1
  have hv : x.v = y.v := by
    funext j
    have h0 := congrFun (congrArg DFunLike.coe h) (Sum.inl (x.σ.1⁻¹ j, (0 : ZMod 3)))
    have h1 := (Prod.mk.inj (Sum.inl.inj h0)).2
    have hσ1 : x.σ.1 (x.σ.1⁻¹ j) = j := x.σ.1.apply_symm_apply j
    have hσ2 : y.σ.1 (x.σ.1⁻¹ j) = j := by rw [← hσ]; exact hσ1
    change (0 : ZMod 3) + x.v (x.σ.1 (x.σ.1⁻¹ j)) = (0 : ZMod 3) + y.v (y.σ.1 (x.σ.1⁻¹ j)) at h1
    simpa only [zero_add, hσ1, hσ2] using h1
  cases x; cases y
  simp only [Semi.mk.injEq]
  exact ⟨hv, hσ⟩

private theorem semi_card (t : ℕ) (Q : Subgroup (Equiv.Perm (Fin t))) :
    Nat.card (Semi t Q) = 3 ^ t * Nat.card Q := by
  let e : Semi t Q ≃ (Fin t → ZMod 3) × Q :=
    { toFun := fun x => (x.v, x.σ)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

private theorem padicValNat_three_factorial_step (m : ℕ) :
    padicValNat 3 (Nat.factorial m) = m / 3 + padicValNat 3 (Nat.factorial (m / 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  cases m with
  | zero => simp
  | succ n =>
    have h1 := padicValNat_factorial (p := 3) (n := n + 1) (b := n + 2)
      (Nat.lt_succ_of_le (Nat.log_le_self 3 (n + 1)))
    have h2 := padicValNat_factorial (p := 3) (n := (n + 1) / 3) (b := n + 1)
      (lt_of_le_of_lt (Nat.log_le_self 3 ((n + 1) / 3)) (Nat.div_lt_self (Nat.succ_pos n) (by decide)))
    rw [h1, h2, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hsub1 : n + 2 - 1 = n + 1 := by omega
    have hsub2 : n + 1 - 1 = n := by omega
    rw [hsub1, hsub2, Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Nat.div_div_eq_div_mul]
    congr 1
    have : 1 + (k + 1) = (1 + k) + 1 := by omega
    rw [this, pow_succ']

theorem card_p3_le_factorial_mul_semi (m : ℕ) (Q : Sylow 3 (Equiv.Perm (Fin (m / 3)))) :
    Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} ≤
      Nat.factorial m * Nat.card (Subgroup (Semi (m / 3) (Q : Subgroup (Equiv.Perm (Fin (m / 3)))))) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let e : (Fin (m / 3) × ZMod 3) ⊕ Fin (m % 3) ≃ Fin m :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin,
        Fintype.card_fin, Nat.mul_comm, Nat.div_add_mod])
  let emb : Semi (m / 3) (Q : Subgroup (Equiv.Perm (Fin (m / 3)))) →* Equiv.Perm (Fin m) :=
    { toFun := fun x => Equiv.permCongr e (semiToPermAux (m / 3) (m % 3) Q x)
      map_one' := by ext a; simp [Equiv.permCongr_apply]
      map_mul' := fun x y => by ext a; simp [Equiv.permCongr_apply, map_mul] }
  have hembInj : Function.Injective emb := fun x y h =>
    semiToPermAux_injective _ _ _ ((Equiv.permCongr e).injective h)
  have hQcard : Nat.card (Q : Subgroup (Equiv.Perm (Fin (m / 3)))) =
      3 ^ padicValNat 3 (Nat.factorial (m / 3)) := by
    rw [Q.card_eq_multiplicity, Nat.card_perm, Nat.card_fin, Nat.factorization_def _ (by decide)]
  have hWcard : Nat.card emb.range = 3 ^ padicValNat 3 (Nat.factorial m) := by
    rw [Nat.card_congr (MonoidHom.ofInjective hembInj).symm.toEquiv, semi_card, hQcard, ← pow_add,
      ← padicValNat_three_factorial_step]
  let W_syl : Sylow 3 (Equiv.Perm (Fin m)) :=
    Sylow.ofCard emb.range (by
      rw [hWcard, Nat.card_perm, Nat.card_fin, Nat.factorization_def _ (by decide)])
  have hconj : ∀ (P : Subgroup (Equiv.Perm (Fin m))), IsPGroup 3 P →
      ∃ g : Equiv.Perm (Fin m), P.map (MulAut.conj g).toMonoidHom ≤ emb.range := by
    intro P hP
    obtain ⟨S, hPS⟩ := hP.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin m)) S W_syl
    refine ⟨g, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxS : x ∈ (S : Subgroup (Equiv.Perm (Fin m))) := hPS hx
    have hxW : g * x * g⁻¹ ∈ (W_syl : Subgroup (Equiv.Perm (Fin m))) := by
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      change (MulAut.conj g)⁻¹ (g * x * g⁻¹) ∈ (S : Subgroup (Equiv.Perm (Fin m)))
      rw [MulAut.conj_inv_apply]
      have hconj_eq : g⁻¹ * (g * x * g⁻¹) * g = x := by group
      rw [hconj_eq]
      exact hxS
    exact hxW
  let enc : {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} →
      Equiv.Perm (Fin m) × Subgroup (Semi (m / 3) (Q : Subgroup (Equiv.Perm (Fin (m / 3))))) := fun P =>
    let g := (hconj P.1 P.2).choose
    (g, (P.1.map (MulAut.conj g).toMonoidHom).comap emb)
  have hencInj : Function.Injective enc := by
    intro P₁ P₂ h
    have hg : (hconj P₁.1 P₁.2).choose = (hconj P₂.1 P₂.2).choose := (Prod.mk.inj h).1
    have hsub : (P₁.1.map (MulAut.conj (hconj P₁.1 P₁.2).choose).toMonoidHom).comap emb =
        (P₂.1.map (MulAut.conj (hconj P₂.1 P₂.2).choose).toMonoidHom).comap emb := (Prod.mk.inj h).2
    have hmap_eq : P₁.1.map (MulAut.conj (hconj P₁.1 P₁.2).choose).toMonoidHom =
        P₂.1.map (MulAut.conj (hconj P₂.1 P₂.2).choose).toMonoidHom := by
      have hmc : ∀ A : Subgroup (Equiv.Perm (Fin m)), A ≤ emb.range → (A.comap emb).map emb = A := by
        intro A hA; ext x
        simp only [Subgroup.mem_map, Subgroup.mem_comap]
        exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => by obtain ⟨y, rfl⟩ := hA hx; exact ⟨y, hx, rfl⟩⟩
      rw [← hmc _ (hconj P₁.1 P₁.2).choose_spec, ← hmc _ (hconj P₂.1 P₂.2).choose_spec, hsub]
    rw [← hg] at hmap_eq
    apply Subtype.ext
    have hinv : ∀ (P : Subgroup (Equiv.Perm (Fin m))) (g : Equiv.Perm (Fin m)),
        (P.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = P := by
      intro P g
      rw [Subgroup.map_map]
      have hc : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id _ := by
        ext x; simp [MulAut.conj_apply]
      rw [hc, Subgroup.map_id]
    rw [← hinv P₁.1 (hconj P₁.1 P₁.2).choose, ← hinv P₂.1 (hconj P₁.1 P₁.2).choose, hmap_eq]
  calc Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P}
      ≤ Nat.card (Equiv.Perm (Fin m) × Subgroup (Semi (m / 3) (Q : Subgroup (Equiv.Perm (Fin (m / 3)))))) :=
        Nat.card_le_card_of_injective enc hencInj
    _ = Nat.factorial m * Nat.card (Subgroup (Semi (m / 3) (Q : Subgroup (Equiv.Perm (Fin (m / 3)))))) := by
        rw [Nat.card_prod, Nat.card_perm, Nat.card_fin]

theorem logb_two_three_le : Real.logb 2 (3 : ℝ) ≤ 8 / 5 := by
  have h : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  norm_num at hlog
  linarith

theorem overhead_bound (m : ℕ) (hm : 3 ≤ m) :
    (16 * (((m / 3 : ℕ) : ℝ) + 1) * (Nat.factorial m : ℝ) * (Nat.factorial (m / 3) : ℝ) *
      (18 : ℝ) ^ (m / 3)) ≤ (2 : ℝ) ^ (6 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  have hm3R : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < m := by linarith
  have hm1R : (1 : ℝ) ≤ m := by linarith
  set t := m / 3
  have ht_le : 3 * t ≤ m := Nat.mul_div_le m 3
  have ht1_le : t + 1 ≤ m := by omega
  have hfac_m : (Nat.factorial m : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hfac_t : (Nat.factorial t : ℝ) ≤ (m : ℝ) ^ t := by
    have h1 : Nat.factorial t ≤ t ^ t := Nat.factorial_le_pow t
    have h2 : t ^ t ≤ m ^ t := Nat.pow_le_pow_left (by omega) t
    exact_mod_cast h1.trans h2
  have h27 : (27 : ℝ) ≤ (m : ℝ) ^ (3 : ℕ) := by exact_mod_cast Nat.pow_le_pow_left hm 3
  have h16 : (16 : ℝ) ≤ (m : ℝ) ^ (3 : ℕ) := by linarith
  have h18 : (18 : ℝ) ≤ (m : ℝ) ^ (3 : ℕ) := by linarith
  have h18t : (18 : ℝ) ^ t ≤ (m : ℝ) ^ (3 * t) := by
    calc (18 : ℝ) ^ t ≤ ((m : ℝ) ^ (3 : ℕ)) ^ t := pow_le_pow_left₀ (by norm_num) h18 t
      _ = (m : ℝ) ^ (3 * t) := by rw [← pow_mul]
  have hprod : 16 * ((t : ℝ) + 1) * (Nat.factorial m : ℝ) * (Nat.factorial t : ℝ) * (18 : ℝ) ^ t ≤
      (m : ℝ) ^ (6 * m) := by
    have ht1R : ((t : ℝ) + 1) ≤ m := by exact_mod_cast ht1_le
    have hstep : 16 * ((t : ℝ) + 1) * (Nat.factorial m : ℝ) * (Nat.factorial t : ℝ) * (18 : ℝ) ^ t ≤
        (m : ℝ) ^ (3 : ℕ) * (m : ℝ) ^ (1 : ℕ) * (m : ℝ) ^ m * (m : ℝ) ^ t * (m : ℝ) ^ (3 * t) := by
      have h1 : 16 * ((t : ℝ) + 1) ≤ (m : ℝ) ^ (3 : ℕ) * (m : ℝ) ^ (1 : ℕ) := by
        rw [pow_one]; exact mul_le_mul h16 ht1R (by positivity) (by positivity)
      have h2 : (Nat.factorial m : ℝ) * (Nat.factorial t : ℝ) ≤ (m : ℝ) ^ m * (m : ℝ) ^ t :=
        mul_le_mul hfac_m hfac_t (by positivity) (by positivity)
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 := mul_le_mul h3 h18t (by positivity) (by positivity)
      linarith
    have hexp : 3 + 1 + m + t + 3 * t ≤ 6 * m := by omega
    calc _ ≤ (m : ℝ) ^ (3 : ℕ) * (m : ℝ) ^ (1 : ℕ) * (m : ℝ) ^ m * (m : ℝ) ^ t * (m : ℝ) ^ (3 * t) := hstep
      _ = (m : ℝ) ^ (3 + 1 + m + t + 3 * t) := by simp only [pow_add]
      _ ≤ (m : ℝ) ^ (6 * m) := pow_le_pow_right₀ hm1R hexp
  have hm_log : (m : ℝ) = (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hmPos).symm
  calc _ ≤ (m : ℝ) ^ (6 * m) := hprod
    _ = (m : ℝ) ^ ((6 * m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ = ((2 : ℝ) ^ Real.logb 2 (m : ℝ)) ^ ((6 * m : ℕ) : ℝ) := by rw [← hm_log]
    _ = (2 : ℝ) ^ (Real.logb 2 (m : ℝ) * ((6 * m : ℕ) : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (6 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by congr 1; push_cast; ring

theorem main_quad_ineq_case1 {m t k1 k2 d1 d2 r : ℝ}
    (hm : 3 * t ≤ m) (ht : 3 * k1 + 3 * k2 ≤ t)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hd10 : 0 ≤ d1) (hd1k1 : d1 ≤ k1)
    (hd20 : 0 ≤ d2) (hd2 : d2 ≤ 2 / 3 * k2)
    (hr : 2 / 3 * d1 ≤ r) (hr3 : 3 * r ≤ t)
    (hsplit : k2 ≤ d1) :
    (r + (d1 + d2)) ^ 2 / 4 + r ^ 2 / 4 + (t - 2 * r + (d1 + d2)) ^ 2 / 4 +
      (d1 * (k1 - d1) + (k1 - d1) * d2) + (5 / 128 : ℝ) * (3 * k2) ^ 2 ≤
      (5 / 128 : ℝ) * m ^ 2 := by
  set f : ℝ := t - 3 * k1 - 3 * k2
  set s1 : ℝ := k1 - d1
  set w : ℝ := d1 - k2
  have hf : 0 ≤ f := by linarith
  have hs1 : 0 ≤ s1 := by linarith
  have hw : 0 ≤ w := by linarith
  have ht0 : 0 ≤ t := by linarith
  have h1 : (r + (d1 + d2)) ^ 2 / 4 + r ^ 2 / 4 + (t - 2 * r + (d1 + d2)) ^ 2 / 4 ≤
      (2 / 3 * d1 + (d1 + 2 / 3 * k2)) ^ 2 / 4 + (2 / 3 * d1) ^ 2 / 4 +
      (t - 2 * (2 / 3 * d1) + (d1 + 2 / 3 * k2)) ^ 2 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2 * t + (d1 + d2) - 3 * (r + 2 / 3 * d1) by linarith)]
  have h2 : d1 * (k1 - d1) + (k1 - d1) * d2 ≤ d1 * s1 + s1 * (2 / 3 * k2) := by nlinarith
  have h3 : (2 / 3 * d1 + (d1 + 2 / 3 * k2)) ^ 2 / 4 + (2 / 3 * d1) ^ 2 / 4 +
      (t - 2 * (2 / 3 * d1) + (d1 + 2 / 3 * k2)) ^ 2 / 4 +
      (d1 * s1 + s1 * (2 / 3 * k2)) + (5 / 128 : ℝ) * (3 * k2) ^ 2 ≤
      (5 / 128 : ℝ) * (3 * t) ^ 2 := by
    have ht_eq : t = f + 3 * (k2 + w + s1) + 3 * k2 := by dsimp [f, s1, w]; ring
    have hd1_eq : d1 = k2 + w := by dsimp [w]; ring
    rw [ht_eq, hd1_eq]
    nlinarith [sq_nonneg f, sq_nonneg s1, sq_nonneg k2, sq_nonneg w,
      mul_nonneg hf hs1, mul_nonneg hf hk2, mul_nonneg hf hw,
      mul_nonneg hs1 hk2, mul_nonneg hs1 hw, mul_nonneg hk2 hw]
  have hm2 : (3 * t) ^ 2 ≤ m ^ 2 := by nlinarith
  linarith

theorem main_quad_ineq_case2 {m t k1 k2 d1 d2 M : ℝ}
    (hm : 3 * t ≤ m) (ht : 3 * k1 + 3 * k2 ≤ t)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hd10 : 0 ≤ d1) (hd1k1 : d1 ≤ k1)
    (hd20 : 0 ≤ d2) (hd2 : d2 ≤ 2 / 3 * k2)
    (hM : 2 * k1 + 8 / 3 * k2 ≤ M) (hMt : M ≤ t)
    (hsplit : d1 ≤ k2) :
    (t - 2 / 3 * M + (d1 + d2)) ^ 2 / 4 + 2 * (M / 3 + (d1 + d2)) ^ 2 / 4 +
      (d1 * (k1 - d1) + (k1 - d1) * d2) + (5 / 128 : ℝ) * (3 * k2) ^ 2 ≤
      (5 / 128 : ℝ) * m ^ 2 := by
  set f : ℝ := t - 3 * k1 - 3 * k2
  set s1 : ℝ := k1 - d1
  set z : ℝ := k2 - d1
  have hf : 0 ≤ f := by linarith
  have hs1 : 0 ≤ s1 := by linarith
  have hz : 0 ≤ z := by linarith
  have ht0 : 0 ≤ t := by linarith
  set M0 : ℝ := 2 * k1 + 8 / 3 * k2
  have h1 : (t - 2 / 3 * M + (d1 + d2)) ^ 2 / 4 + 2 * (M / 3 + (d1 + d2)) ^ 2 / 4 ≤
      (t - 2 / 3 * M0 + (d1 + 2 / 3 * k2)) ^ 2 / 4 + 2 * (M0 / 3 + (d1 + 2 / 3 * k2)) ^ 2 / 4 := by
    have hM0t : M0 ≤ t := by dsimp [M0]; linarith
    have hM_step : (t - 2 / 3 * M + (d1 + d2)) ^ 2 + 2 * (M / 3 + (d1 + d2)) ^ 2 ≤
        (t - 2 / 3 * M0 + (d1 + d2)) ^ 2 + 2 * (M0 / 3 + (d1 + d2)) ^ 2 := by
      have hid : ((t - 2 / 3 * M0 + (d1 + d2)) ^ 2 + 2 * (M0 / 3 + (d1 + d2)) ^ 2) -
          ((t - 2 / 3 * M + (d1 + d2)) ^ 2 + 2 * (M / 3 + (d1 + d2)) ^ 2) =
          (2 / 3 : ℝ) * (M - M0) * (2 * t - (M + M0)) := by ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ 2 * t - (M + M0) by linarith)]
    have hd_step : (t - 2 / 3 * M0 + (d1 + d2)) ^ 2 + 2 * (M0 / 3 + (d1 + d2)) ^ 2 ≤
        (t - 2 / 3 * M0 + (d1 + 2 / 3 * k2)) ^ 2 + 2 * (M0 / 3 + (d1 + 2 / 3 * k2)) ^ 2 := by
      nlinarith
    linarith
  have h2 : d1 * (k1 - d1) + (k1 - d1) * d2 ≤ d1 * s1 + s1 * (2 / 3 * k2) := by nlinarith
  have h3 : (t - 2 / 3 * M0 + (d1 + 2 / 3 * k2)) ^ 2 / 4 + 2 * (M0 / 3 + (d1 + 2 / 3 * k2)) ^ 2 / 4 +
      (d1 * s1 + s1 * (2 / 3 * k2)) + (5 / 128 : ℝ) * (3 * k2) ^ 2 ≤
      (5 / 128 : ℝ) * (3 * t) ^ 2 := by
    have ht_eq : t = f + 3 * (d1 + s1) + 3 * (d1 + z) := by dsimp [f, s1, z]; ring
    have hk2_eq : k2 = d1 + z := by dsimp [z]; ring
    have hM0_eq : M0 = 2 * (d1 + s1) + 8 / 3 * (d1 + z) := by dsimp [M0, s1, z]; ring
    rw [ht_eq, hM0_eq, hk2_eq]
    nlinarith [sq_nonneg f, sq_nonneg s1, sq_nonneg d1, sq_nonneg z,
      mul_nonneg hf hs1, mul_nonneg hf hd10, mul_nonneg hf hz,
      mul_nonneg hs1 hd10, mul_nonneg hs1 hz, mul_nonneg hd10 hz]
  have hm2 : (3 * t) ^ 2 ≤ m ^ 2 := by nlinarith
  linarith

theorem reduce_main : H1 → H2 → H3 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1_H2_R1.H2 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro h1 h2 h3
  have hstep : ∀ m : ℕ,
      (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ) ≤
        (3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (9 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm3 : m < 3
      · have hcard1 : Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} ≤ 1 := by
          have hsub : Subsingleton {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} := by
            refine ⟨fun P₁ P₂ => Subtype.ext ?_⟩
            have hbot : ∀ P : Subgroup (Equiv.Perm (Fin m)), IsPGroup 3 P → P = ⊥ := by
              intro P hP
              obtain ⟨e, he⟩ := (IsPGroup.iff_card (p := 3) (G := P)).mp hP
              have hdvd : 3 ^ e ∣ Nat.factorial m := by
                rw [← he]
                have h := Subgroup.card_subgroup_dvd_card P
                rwa [Nat.card_perm, Nat.card_fin] at h
              have he0 : e = 0 := by
                by_contra hne
                have h3' : 3 ∣ Nat.factorial m := dvd_trans (dvd_pow_self 3 hne) hdvd
                have hfac : m = 0 ∨ m = 1 ∨ m = 2 := by omega
                rcases hfac with rfl | rfl | rfl <;> norm_num at h3'
              rw [he0, pow_zero] at he
              exact Subgroup.eq_bot_of_card_eq P he
            rw [hbot P₁.1 P₁.2, hbot P₂.1 P₂.2]
          exact Finite.card_le_one_iff_subsingleton.mpr hsub
        have h1' : (1 : ℝ) ≤ (3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have h2' : (1 : ℝ) ≤ (2 : ℝ) ^ (9 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          apply Real.one_le_rpow (by norm_num)
          have hlog : 0 ≤ Real.logb 2 (m : ℝ) := by
            rcases Nat.eq_zero_or_pos m with rfl | hpos
            · simp
            · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
          positivity
        calc (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ)
            ≤ 1 := by exact_mod_cast hcard1
          _ = 1 * 1 := by ring
          _ ≤ _ := mul_le_mul h1' h2' (by norm_num) (by positivity)
      · have hm_ge3 : 3 ≤ m := by omega
        set t := m / 3
        have ht1 : 1 ≤ t := by omega
        have h3t : 3 * t ≤ m := Nat.mul_div_le m 3
        let Q : Sylow 3 (Equiv.Perm (Fin t)) := default
        have hQ3 : IsPGroup 3 (Q : Subgroup (Equiv.Perm (Fin t))) := Q.isPGroup'
        have hstep1 := card_p3_le_factorial_mul_semi m Q
        let S1of (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t)))) : Finset (Fin t) :=
          Finset.univ.filter (fun x : Fin t => Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x) = 3)
        let S2of (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t)))) : Finset (Fin t) :=
          Finset.univ.filter (fun x : Fin t => 9 ≤ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x))
        let J1sub (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t)))) : Subgroup (Equiv.Perm (Fin t)) :=
          { carrier := {g | g ∈ J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype ∧ ∀ x ∈ S2of J, g x = x}
            mul_mem' := fun ha hb => ⟨(J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype).mul_mem ha.1 hb.1, fun x hx => by
              simp [Equiv.Perm.mul_apply, ha.2 x hx, hb.2 x hx]⟩
            one_mem' := ⟨(J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype).one_mem, fun _ _ => rfl⟩
            inv_mem' := fun ha => ⟨(J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype).inv_mem ha.1, fun x hx =>
              (Equiv.symm_apply_eq _).mpr (ha.2 x hx).symm⟩ }
        have hJ1_card_eq : ∀ (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t)))) (S₂ : Finset (Fin t)),
            S2of J = S₂ →
            Nat.card {g : J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype // ∀ x ∈ S₂, g.1 x = x} = Nat.card (J1sub J) := by
          intro J S₂ hS₂
          refine Nat.card_congr
            { toFun := fun g => ⟨g.1.1, ⟨g.1.2, fun x hx => g.2 x (hS₂ ▸ hx)⟩⟩
              invFun := fun g => ⟨⟨g.1, g.2.1⟩, fun x hx => g.2.2 x (hS₂.symm ▸ hx)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hJ1_pow : ∀ J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))),
            ∃ d₁ : ℕ, Nat.card (J1sub J) = 3 ^ d₁ := fun J => by
          have hJ1p : IsPGroup 3 (J1sub J) := fun ⟨g, hg⟩ => by
            obtain ⟨q, _, rfl⟩ := hg.1
            obtain ⟨e, he⟩ := hQ3 q
            exact ⟨e, Subtype.ext (by simpa using congrArg Subtype.val he)⟩
          exact (IsPGroup.iff_card (p := 3) (G := J1sub J)).mp hJ1p
        let d1of (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t)))) : ℕ := (hJ1_pow J).choose
        have hd1_le_t : ∀ J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))), d1of J ≤ t := fun J => by
          have hcard : 3 ^ d1of J ≤ 3 ^ t := by
            rw [← (hJ1_pow J).choose_spec]
            have hdvd : Nat.card (J1sub J) ∣ Nat.factorial t := by
              have h := Subgroup.card_subgroup_dvd_card (J1sub J)
              rwa [Nat.card_perm, Nat.card_fin] at h
            have hpow : Nat.card (J1sub J) ∣ 3 ^ padicValNat 3 (Nat.factorial t) := by
              rw [(hJ1_pow J).choose_spec] at hdvd ⊢
              exact Nat.pow_dvd_pow 3 ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero t)).mp hdvd)
            have hvp : padicValNat 3 (Nat.factorial t) ≤ t := by
              have hfac := sub_one_mul_padicValNat_factorial (p := 3) t
              omega
            exact (Nat.le_of_dvd (by positivity) hpow).trans (Nat.pow_le_pow_right (by decide) hvp)
          exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hcard
        let ParamTriple := {p : (Finset (Fin t) × Finset (Fin t)) × Fin (t + 1) // Disjoint p.1.1 p.1.2}
        let _ : Fintype ParamTriple := Fintype.ofFinite _
        have hParam_card : Fintype.card ParamTriple ≤ 3 ^ t * (t + 1) := by
          let enc : ParamTriple → (Fin t → Fin 3) × Fin (t + 1) := fun p =>
            (fun x => if x ∈ p.1.1.1 then 1 else if x ∈ p.1.1.2 then 2 else 0, p.1.2)
          have henc : Function.Injective enc := by
            intro p₁ p₂ h
            have hfn := (Prod.mk.inj h).1
            have hd := (Prod.mk.inj h).2
            apply Subtype.ext; apply Prod.ext _ hd; apply Prod.ext
            · ext x
              have hx := congrFun hfn x
              by_cases hc1 : x ∈ p₁.1.1.1 <;> by_cases hc2 : x ∈ p₂.1.1.1
              · simp [hc1, hc2]
              · by_cases hc2' : x ∈ p₂.1.1.2 <;> simp [hc1, hc2, hc2'] at hx
              · by_cases hc1' : x ∈ p₁.1.1.2 <;> simp [hc1, hc2, hc1'] at hx
              · simp [hc1, hc2]
            · ext x
              have hx := congrFun hfn x
              have hdis1 := Finset.disjoint_left.mp p₁.2
              have hdis2 := Finset.disjoint_left.mp p₂.2
              by_cases hc1 : x ∈ p₁.1.1.2 <;> by_cases hc2 : x ∈ p₂.1.1.2
              · simp [hc1, hc2]
              · have hn1 : x ∉ p₁.1.1.1 := fun hc => hdis1 hc hc1
                by_cases hc2' : x ∈ p₂.1.1.1 <;> simp [hc1, hc2, hn1, hc2'] at hx
              · have hn2 : x ∉ p₂.1.1.1 := fun hc => hdis2 hc hc2
                by_cases hc1' : x ∈ p₁.1.1.1 <;> simp [hc1, hc2, hn2, hc1'] at hx
              · simp [hc1, hc2]
          calc Fintype.card ParamTriple
              ≤ Fintype.card ((Fin t → Fin 3) × Fin (t + 1)) := Fintype.card_le_of_injective enc henc
            _ = 3 ^ t * (t + 1) := by simp [Fintype.card_prod]
        have hperTriple : ∀ p : ParamTriple,
            (Nat.card {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
              S1of (H.map (semiProj t Q)) = p.1.1.1 ∧
              S2of (H.map (semiProj t Q)) = p.1.1.2 ∧
              Nat.card (J1sub (H.map (semiProj t Q))) = 3 ^ p.1.2.1} : ℝ) ≤
            (Nat.factorial t : ℝ) * (16 * (6 : ℝ) ^ t) *
              ((3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ))) := by
          intro p
          set S₁ := p.1.1.1
          set S₂ := p.1.1.2
          set d₁ := p.1.2.1
          let JProp (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t)))) : Prop :=
            (∀ x : Fin t, x ∈ S₁ ↔ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x) = 3) ∧
            (∀ x : Fin t, x ∈ S₂ ↔ 9 ≤ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x)) ∧
            Nat.card {g : J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype // ∀ x ∈ S₂, g.1 x = x} = 3 ^ d₁
          have hJProp_iff : ∀ J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))),
              JProp J ↔ S1of J = S₁ ∧ S2of J = S₂ ∧ Nat.card (J1sub J) = 3 ^ d₁ := fun J => by
            constructor
            · rintro ⟨hs1, hs2, hd⟩
              have e1 : S1of J = S₁ := by ext x; simp [S1of, hs1]
              have e2 : S2of J = S₂ := by ext x; simp [S2of, hs2]
              rw [hJ1_card_eq J S₂ e2] at hd
              exact ⟨e1, e2, hd⟩
            · rintro ⟨e1, e2, hd⟩
              refine ⟨fun x => by rw [← e1]; simp [S1of], fun x => by rw [← e2]; simp [S2of], ?_⟩
              rw [hJ1_card_eq J S₂ e2]; exact hd
          let JSet := {J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))) // JProp J}
          let _ : Fintype JSet := Fintype.ofFinite _
          by_cases hJne : Nonempty JSet
          · obtain ⟨h3S1, h3S2, hd1_le_k1, hJcard, hJall⟩ := h1 t Q S₁ S₂ d₁ p.2 hJne
            set k₁ := S₁.card / 3
            set k₂ := S₂.card / 3
            have hS1_eq : 3 * k₁ = S₁.card := Nat.mul_div_cancel' h3S1
            have hS2_eq : 3 * k₂ = S₂.card := Nat.mul_div_cancel' h3S2
            have h3k_le : 3 * k₁ + 3 * k₂ ≤ t := by
              have hu : S₁.card + S₂.card ≤ t := by
                have h1 : (S₁ ∪ S₂).card ≤ t := by
                  simpa [Fintype.card_fin] using Finset.card_le_univ (S₁ ∪ S₂)
                have hdis : Disjoint S₁ S₂ := p.2
                rwa [Finset.card_union_of_disjoint hdis] at h1
              omega
            set d₂ := 2 * (S₂.card / 9)
            have hd2_le : (d₂ : ℝ) ≤ 2 / 3 * (k₂ : ℝ) := by
              have hnat : 3 * d₂ ≤ 2 * k₂ := by
                have h9 : 9 * (S₂.card / 9) ≤ S₂.card := Nat.mul_div_le S₂.card 9
                omega
              have hR : 3 * (d₂ : ℝ) ≤ 2 * (k₂ : ℝ) := by exact_mod_cast hnat
              linarith
            have hS2_lt : S₂.card < m := by omega
            have hIH := ih S₂.card hS2_lt
            have hlog_step : (9 : ℝ) * (S₂.card : ℝ) * Real.logb 2 (S₂.card : ℝ) ≤
                3 * (m : ℝ) * Real.logb 2 (m : ℝ) := by
              by_cases hS20 : S₂.card = 0
              · rw [hS20]; simp only [Nat.cast_zero, mul_zero, Real.logb_zero]
                have hlogm : 0 ≤ Real.logb 2 (m : ℝ) :=
                  Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
                positivity
              · have h1' : (1 : ℝ) ≤ S₂.card := by exact_mod_cast Nat.pos_of_ne_zero hS20
                have hle : (S₂.card : ℝ) ≤ m := by exact_mod_cast hS2_lt.le
                have hlog_le : Real.logb 2 (S₂.card : ℝ) ≤ Real.logb 2 (m : ℝ) :=
                  Real.logb_le_logb_of_le (by norm_num) (by linarith) hle
                have hlog_nn : 0 ≤ Real.logb 2 (S₂.card : ℝ) := Real.logb_nonneg (by norm_num) h1'
                have h9k : (9 : ℝ) * (S₂.card : ℝ) ≤ 3 * (m : ℝ) := by
                  have hnat : 9 * S₂.card ≤ 3 * m := by omega
                  exact_mod_cast hnat
                exact mul_le_mul h9k hlog_le hlog_nn (by positivity)
            set A_pow : ℝ := (3 : ℝ) ^ (d₁ * (k₁ - d₁) + (k₁ - d₁) * d₂) *
              (3 : ℝ) ^ ((5 / 128 : ℝ) * (S₂.card : ℝ) ^ 2)
            have hA_pos : 0 < A_pow := by positivity
            have hJ_rew : (Nat.card JSet : ℝ) ≤
                (Nat.factorial t : ℝ) * 2 * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ)) * A_pow := by
              have hIH' : (Nat.card {P : Subgroup (Equiv.Perm (Fin S₂.card)) // IsPGroup 3 P} : ℝ) ≤
                  (3 : ℝ) ^ ((5 / 128 : ℝ) * (S₂.card : ℝ) ^ 2) *
                    (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
                hIH.trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_step) (by positivity))
              calc (Nat.card JSet : ℝ)
                  ≤ (Nat.factorial t : ℝ) * (2 * (3 : ℝ) ^ (d₁ * (k₁ - d₁) + (k₁ - d₁) * d₂)) *
                      (Nat.card {P : Subgroup (Equiv.Perm (Fin S₂.card)) // IsPGroup 3 P} : ℝ) := hJcard
                _ ≤ (Nat.factorial t : ℝ) * (2 * (3 : ℝ) ^ (d₁ * (k₁ - d₁) + (k₁ - d₁) * d₂)) *
                      ((3 : ℝ) ^ ((5 / 128 : ℝ) * (S₂.card : ℝ) ^ 2) *
                        (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ))) :=
                    mul_le_mul_of_nonneg_left hIH' (by positivity)
                _ = _ := by dsimp only [A_pow]; ring
            have hFiberJ : ∀ J : JSet,
                (Nat.card {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
                  H.map (semiProj t Q) = J.1} : ℝ) * A_pow ≤
                (8 * (6 : ℝ) ^ t) * (3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) := by
              intro J
              obtain ⟨⟨gen, hgen⟩, ⟨z, r, hzJ, hzcent, hz3, hzr, h2d1⟩, ⟨g, M, hgJ, hgM, h9M⟩⟩ :=
                hJall J.1 J.2
              have hS2R : (S₂.card : ℝ) = 3 * (k₂ : ℝ) := by exact_mod_cast hS2_eq.symm
              by_cases hsplit : k₂ ≤ d₁
              · have h3r_le_t : 3 * r ≤ t := by
                  rw [← hzr]
                  simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun x : Fin t => z.1 x ≠ x))
                have hfb1 := h2 t Q (Semi t Q) (semiProj t Q) (semiBaseEmb t Q)
                  (semiBaseEmb_inj t Q) (semiBaseEmb_range t Q) (semiBaseEmb_conj t Q)
                  J.1 (d₁ + d₂) gen hgen z r hzJ hzcent hz3 hzr
                have hquad := main_quad_ineq_case1
                  (m := (m : ℝ)) (t := (t : ℝ)) (k1 := (k₁ : ℝ)) (k2 := (k₂ : ℝ))
                  (d1 := (d₁ : ℝ)) (d2 := (d₂ : ℝ)) (r := (r : ℝ))
                  (by exact_mod_cast h3t) (by exact_mod_cast h3k_le)
                  (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                  (by exact_mod_cast hd1_le_k1) (Nat.cast_nonneg _) hd2_le
                  (by
                    have h2d1R : 2 * (d₁ : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast h2d1
                    linarith)
                  (by exact_mod_cast h3r_le_t) (by exact_mod_cast hsplit)
                dsimp only [A_pow]
                calc _ ≤ ((8 * (6 : ℝ) ^ t) * (3 : ℝ) ^ (((r : ℝ) + ((d₁ + d₂ : ℕ) : ℝ)) ^ 2 / 4 +
                        (r : ℝ) ^ 2 / 4 + ((t : ℝ) - 2 * (r : ℝ) + ((d₁ + d₂ : ℕ) : ℝ)) ^ 2 / 4)) *
                      ((3 : ℝ) ^ (((d₁ * (k₁ - d₁) + (k₁ - d₁) * d₂ : ℕ) : ℝ)) *
                        (3 : ℝ) ^ ((5 / 128 : ℝ) * (S₂.card : ℝ) ^ 2)) := by
                      rw [Real.rpow_natCast]
                      exact mul_le_mul_of_nonneg_right hfb1 (by positivity)
                  _ = (8 * (6 : ℝ) ^ t) * (3 : ℝ) ^ ((((r : ℝ) + ((d₁ : ℝ) + (d₂ : ℝ))) ^ 2 / 4 +
                        (r : ℝ) ^ 2 / 4 + ((t : ℝ) - 2 * (r : ℝ) + ((d₁ : ℝ) + (d₂ : ℝ))) ^ 2 / 4) +
                        ((d₁ : ℝ) * ((k₁ : ℝ) - (d₁ : ℝ)) + ((k₁ : ℝ) - (d₁ : ℝ)) * (d₂ : ℝ)) +
                        (5 / 128 : ℝ) * (3 * (k₂ : ℝ)) ^ 2) := by
                      rw [← mul_assoc, mul_assoc (8 * (6 : ℝ) ^ t), mul_assoc (8 * (6 : ℝ) ^ t),
                        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
                      congr 2; rw [hS2R]; push_cast; rw [Nat.cast_sub hd1_le_k1]
                  _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hquad) (by positivity)
              · have hMt : M ≤ t := by
                  rw [← hgM]
                  simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun x : Fin t => g.1 x ≠ x))
                have hM_ge : 2 * (k₁ : ℝ) + 8 / 3 * (k₂ : ℝ) ≤ (M : ℝ) := by
                  rw [← hS1_eq, ← hS2_eq] at h9M
                  have hR : 6 * (3 * (k₁ : ℝ)) + 8 * (3 * (k₂ : ℝ)) ≤ 9 * (M : ℝ) := by exact_mod_cast h9M
                  linarith
                have hJ_p3 : IsPGroup 3 J.1 := fun x => by
                  obtain ⟨e, he⟩ := hQ3 x.1; exact ⟨e, Subtype.ext he⟩
                have hfb2 := h3 t ht1 Q (Semi t Q) (semiProj t Q) (semiBaseEmb t Q)
                  (semiBaseEmb_inj t Q) (semiBaseEmb_range t Q) (semiBaseEmb_conj t Q)
                  J.1 hJ_p3 (d₁ + d₂) gen hgen g M hgJ hgM
                have h46 : (4 : ℝ) ^ t ≤ 8 * (6 : ℝ) ^ t := by
                  have h1' : (4 : ℝ) ^ t ≤ (6 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
                  nlinarith [show (0 : ℝ) ≤ (6 : ℝ) ^ t by positivity]
                have hquad := main_quad_ineq_case2
                  (m := (m : ℝ)) (t := (t : ℝ)) (k1 := (k₁ : ℝ)) (k2 := (k₂ : ℝ))
                  (d1 := (d₁ : ℝ)) (d2 := (d₂ : ℝ)) (M := (M : ℝ))
                  (by exact_mod_cast h3t) (by exact_mod_cast h3k_le)
                  (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                  (by exact_mod_cast hd1_le_k1) (Nat.cast_nonneg _) hd2_le
                  hM_ge (by exact_mod_cast hMt) (by exact_mod_cast (by omega : d₁ ≤ k₂))
                dsimp only [A_pow]
                calc _ ≤ ((8 * (6 : ℝ) ^ t) * (3 : ℝ) ^ (((t : ℝ) - 2 / 3 * (M : ℝ) + ((d₁ + d₂ : ℕ) : ℝ)) ^ 2 / 4 +
                        2 * ((M : ℝ) / 3 + ((d₁ + d₂ : ℕ) : ℝ)) ^ 2 / 4)) *
                      ((3 : ℝ) ^ (((d₁ * (k₁ - d₁) + (k₁ - d₁) * d₂ : ℕ) : ℝ)) *
                        (3 : ℝ) ^ ((5 / 128 : ℝ) * (S₂.card : ℝ) ^ 2)) := by
                      rw [Real.rpow_natCast]
                      have hfb2' := hfb2.trans (mul_le_mul_of_nonneg_right h46 (by positivity))
                      exact mul_le_mul_of_nonneg_right hfb2' (by positivity)
                  _ = (8 * (6 : ℝ) ^ t) * (3 : ℝ) ^ ((((t : ℝ) - 2 / 3 * (M : ℝ) + ((d₁ : ℝ) + (d₂ : ℝ))) ^ 2 / 4 +
                        2 * ((M : ℝ) / 3 + ((d₁ : ℝ) + (d₂ : ℝ))) ^ 2 / 4) +
                        ((d₁ : ℝ) * ((k₁ : ℝ) - (d₁ : ℝ)) + ((k₁ : ℝ) - (d₁ : ℝ)) * (d₂ : ℝ)) +
                        (5 / 128 : ℝ) * (3 * (k₂ : ℝ)) ^ 2) := by
                      rw [← mul_assoc, mul_assoc (8 * (6 : ℝ) ^ t), mul_assoc (8 * (6 : ℝ) ^ t),
                        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
                      congr 2; rw [hS2R]; push_cast; rw [Nat.cast_sub hd1_le_k1]
                  _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hquad) (by positivity)
            let HTriple := {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
              S1of (H.map (semiProj t Q)) = S₁ ∧ S2of (H.map (semiProj t Q)) = S₂ ∧
              Nat.card (J1sub (H.map (semiProj t Q))) = 3 ^ d₁}
            let _ : Fintype HTriple := Fintype.ofFinite _
            let _ : ∀ J : JSet, Fintype {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
                H.map (semiProj t Q) = J.1} := fun _ => Fintype.ofFinite _
            have hsumH : (Nat.card HTriple : ℝ) =
                ∑ J : JSet, (Nat.card {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
                  H.map (semiProj t Q) = J.1} : ℝ) := by
              have hnat : Nat.card HTriple =
                  ∑ J : JSet, Nat.card {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
                    H.map (semiProj t Q) = J.1} := by
                let fH : HTriple → JSet := fun H => ⟨H.1.map (semiProj t Q), (hJProp_iff _).mpr H.2⟩
                let _ : ∀ J : JSet, Fintype {H : HTriple // fH H = J} := fun _ => Fintype.ofFinite _
                rw [Nat.card_eq_fintype_card]
                calc Fintype.card HTriple
                    = Fintype.card (Σ J : JSet, {H : HTriple // fH H = J}) :=
                      (Fintype.card_congr (Equiv.sigmaFiberEquiv fH)).symm
                  _ = ∑ J : JSet, Fintype.card {H : HTriple // fH H = J} := Fintype.card_sigma
                  _ = ∑ J : JSet, Nat.card {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
                        H.map (semiProj t Q) = J.1} :=
                      Finset.sum_congr rfl fun J _ => by
                        rw [Nat.card_eq_fintype_card]
                        exact Fintype.card_congr
                          { toFun := fun ⟨H, hH⟩ => ⟨H.1, congrArg Subtype.val hH⟩
                            invFun := fun ⟨H, hH⟩ => ⟨⟨H, hH.symm ▸ (hJProp_iff _).mp J.2⟩, Subtype.ext hH⟩
                            left_inv := fun _ => rfl
                            right_inv := fun _ => rfl }
              exact_mod_cast hnat
            have hcomb : (Nat.card HTriple : ℝ) * A_pow ≤
                ((Nat.factorial t : ℝ) * (16 * (6 : ℝ) ^ t) *
                  ((3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ)))) * A_pow := by
              calc (Nat.card HTriple : ℝ) * A_pow
                  = ∑ J : JSet, (Nat.card {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
                      H.map (semiProj t Q) = J.1} : ℝ) * A_pow := by rw [hsumH, Finset.sum_mul]
                _ ≤ ∑ _ : JSet, ((8 * (6 : ℝ) ^ t) * (3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2)) :=
                    Finset.sum_le_sum (fun J _ => hFiberJ J)
                _ = (Nat.card JSet : ℝ) * ((8 * (6 : ℝ) ^ t) * (3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2)) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
                _ ≤ ((Nat.factorial t : ℝ) * 2 * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ)) * A_pow) *
                      ((8 * (6 : ℝ) ^ t) * (3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2)) :=
                    mul_le_mul_of_nonneg_right hJ_rew (by positivity)
                _ = _ := by ring
            exact le_of_mul_le_mul_right hcomb hA_pos
          · have hemp : IsEmpty {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
                S1of (H.map (semiProj t Q)) = S₁ ∧ S2of (H.map (semiProj t Q)) = S₂ ∧
                Nat.card (J1sub (H.map (semiProj t Q))) = 3 ^ d₁} :=
              ⟨fun H => hJne ⟨⟨H.1.map (semiProj t Q), (hJProp_iff _).mpr H.2⟩⟩⟩
            rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
            simp only [Nat.cast_zero]; positivity
        let _ : Fintype (Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t))))) := Fintype.ofFinite _
        let _ : ∀ p : ParamTriple, Fintype {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
            S1of (H.map (semiProj t Q)) = p.1.1.1 ∧ S2of (H.map (semiProj t Q)) = p.1.1.2 ∧
            Nat.card (J1sub (H.map (semiProj t Q))) = 3 ^ p.1.2.1} := fun _ => Fintype.ofFinite _
        have hSemi_sum : (Nat.card (Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t))))) : ℝ) =
            ∑ p : ParamTriple, (Nat.card {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
              S1of (H.map (semiProj t Q)) = p.1.1.1 ∧ S2of (H.map (semiProj t Q)) = p.1.1.2 ∧
              Nat.card (J1sub (H.map (semiProj t Q))) = 3 ^ p.1.2.1} : ℝ) := by
          have hnat : Nat.card (Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t))))) =
              ∑ p : ParamTriple, Nat.card {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
                S1of (H.map (semiProj t Q)) = p.1.1.1 ∧ S2of (H.map (semiProj t Q)) = p.1.1.2 ∧
                Nat.card (J1sub (H.map (semiProj t Q))) = 3 ^ p.1.2.1} := by
            let fP : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) → ParamTriple := fun H =>
              let J := H.map (semiProj t Q)
              ⟨((S1of J, S2of J), ⟨d1of J, Nat.lt_succ_of_le (hd1_le_t J)⟩), by
                rw [Finset.disjoint_filter]; intro x _ hc3 hc9; omega⟩
            let _ : ∀ p : ParamTriple,
                Fintype {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) // fP H = p} :=
              fun _ => Fintype.ofFinite _
            rw [Nat.card_eq_fintype_card]
            calc Fintype.card (Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))))
                = Fintype.card (Σ p : ParamTriple,
                    {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) // fP H = p}) :=
                  (Fintype.card_congr (Equiv.sigmaFiberEquiv fP)).symm
              _ = ∑ p : ParamTriple, Fintype.card
                    {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) // fP H = p} :=
                  Fintype.card_sigma
              _ = ∑ p : ParamTriple, Nat.card {H : Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t)))) //
                    S1of (H.map (semiProj t Q)) = p.1.1.1 ∧ S2of (H.map (semiProj t Q)) = p.1.1.2 ∧
                    Nat.card (J1sub (H.map (semiProj t Q))) = 3 ^ p.1.2.1} :=
                  Finset.sum_congr rfl fun p _ => by
                    rw [Nat.card_eq_fintype_card]
                    exact Fintype.card_congr
                      { toFun := fun ⟨H, hH⟩ =>
                          ⟨H, congrArg (fun q : ParamTriple => q.1.1.1) hH,
                            congrArg (fun q : ParamTriple => q.1.1.2) hH,
                            by
                              have h3 : d1of (H.map (semiProj t Q)) = p.1.2.1 :=
                                congrArg (fun q : ParamTriple => q.1.2.1) hH
                              rw [← h3]; exact (hJ1_pow (H.map (semiProj t Q))).choose_spec⟩
                        invFun := fun ⟨H, hc1, hc2, hc3⟩ =>
                          ⟨H, Subtype.ext (Prod.ext (Prod.ext hc1 hc2) (Fin.ext
                            (Nat.pow_right_injective (by decide : 2 ≤ 3)
                              (((hJ1_pow (H.map (semiProj t Q))).choose_spec).symm.trans hc3))))⟩
                        left_inv := fun ⟨_, _⟩ => rfl
                        right_inv := fun ⟨_, _, _, _⟩ => rfl }
          exact_mod_cast hnat
        have hSemi_bd : (Nat.card (Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t))))) : ℝ) ≤
            ((3 : ℝ) ^ t * ((t : ℝ) + 1)) * ((Nat.factorial t : ℝ) * (16 * (6 : ℝ) ^ t) *
              ((3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ)))) := by
          rw [hSemi_sum]
          calc _ ≤ ∑ _ : ParamTriple, ((Nat.factorial t : ℝ) * (16 * (6 : ℝ) ^ t) *
                  ((3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ)))) :=
                Finset.sum_le_sum (fun p _ => hperTriple p)
            _ = (Fintype.card ParamTriple : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ ((3 : ℝ) ^ t * ((t : ℝ) + 1)) * _ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hParam_card) (by positivity)
        have h18 : (3 : ℝ) ^ t * (6 : ℝ) ^ t = (18 : ℝ) ^ t := by rw [← mul_pow]; norm_num
        calc (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ)
            ≤ (Nat.factorial m : ℝ) * (Nat.card (Subgroup (Semi t (Q : Subgroup (Equiv.Perm (Fin t))))) : ℝ) := by
              exact_mod_cast hstep1
          _ ≤ (Nat.factorial m : ℝ) * (((3 : ℝ) ^ t * ((t : ℝ) + 1)) * ((Nat.factorial t : ℝ) * (16 * (6 : ℝ) ^ t) *
                ((3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ))))) :=
              mul_le_mul_of_nonneg_left hSemi_bd (Nat.cast_nonneg _)
          _ = (16 * (((m / 3 : ℕ) : ℝ) + 1) * (Nat.factorial m : ℝ) * (Nat.factorial (m / 3) : ℝ) *
                ((3 : ℝ) ^ t * (6 : ℝ) ^ t)) *
              ((3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ))) := by ring
          _ = (16 * (((m / 3 : ℕ) : ℝ) + 1) * (Nat.factorial m : ℝ) * (Nat.factorial (m / 3) : ℝ) * (18 : ℝ) ^ t) *
              ((3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ))) := by rw [h18]
          _ ≤ (2 : ℝ) ^ (6 * (m : ℝ) * Real.logb 2 (m : ℝ)) *
              ((3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ))) :=
              mul_le_mul_of_nonneg_right (overhead_bound m hm_ge3) (by positivity)
          _ = (3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) *
              ((2 : ℝ) ^ (6 * (m : ℝ) * Real.logb 2 (m : ℝ)) * (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ))) := by ring
          _ = (3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (9 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 2; ring
  refine ⟨9, by norm_num, ?_⟩
  intro m _
  have hm_bd := hstep m
  have h3_log : (3 : ℝ) = (2 : ℝ) ^ Real.logb 2 (3 : ℝ) :=
    (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
  have hexp : Real.logb 2 (3 : ℝ) * ((5 / 128 : ℝ) * (m : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 / 16 := by
    have h := logb_two_three_le
    nlinarith [sq_nonneg (m : ℝ)]
  calc (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ)
      ≤ (3 : ℝ) ^ ((5 / 128 : ℝ) * (m : ℝ) ^ 2) * (2 : ℝ) ^ (9 * (m : ℝ) * Real.logb 2 (m : ℝ)) := hm_bd
    _ = (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * ((5 / 128 : ℝ) * (m : ℝ) ^ 2)) *
          (2 : ℝ) ^ (9 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
        conv_lhs => rw [h3_log]
        rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16) * (2 : ℝ) ^ (9 * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)
    _ = (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + 9 * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
        (Real.rpow_add (by norm_num) _ _).symm

end WreathHelpers

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1_H2_R1.H2 :=
  WreathHelpers.reduce_main

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1_H2_R1_H2_R1
