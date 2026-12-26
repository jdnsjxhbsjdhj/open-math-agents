import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- This reuses the checked rational Mordell–Weil proof for the parent H1.

/-! Mordell-Weil theorem over ℚ applied to positive squarefree quadratic twists. -/

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H1

open WeierstrassCurve Polynomial NumberField IsDedekindDomain
open WeierstrassCurve.Affine (Point equation_iff negY addX addY negAddY nonsingular_add nonsingular_neg slope_of_X_ne slope_of_Y_ne)
open WeierstrassCurve.Affine.Point (add_of_Y_eq add_some)
open Units (val_mul val_inv_eq_inv_val val_pow_eq_pow_val val_mk0)
open Additive (toMul ofMul)
open Classical (choose choose_spec)
open Finite (of_injective of_equiv of_surjective)
open scoped nonZeroDivisors

abbrev twoSub (G : Type*) [AddCommGroup G] : AddSubgroup G := (nsmulAddMonoidHom 2 : G →+ G).range
abbrev sqSub (G : Type*) [CommGroup G] : Subgroup G := (powMonoidHom 2 : G →* G).range
noncomputable abbrev scZ (A B : ℤ) : Affine ℤ := ⟨0, 0, 0, A, B⟩
noncomputable abbrev sc (A B : ℤ) (K : Type*) [Field K] : Affine K := (scZ A B)⁄K
abbrev Pt (A B : ℤ) (K : Type*) [Field K] := (sc A B K).Point

lemma nz {α : Type*} [AddGroup α] {a b : α} (h : a ≠ b) : a - b ≠ 0 := sub_ne_zero.mpr h
lemma cast_ne {n : ℕ} (h : 0 < n) : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'

section VC

variable {F : Type*} [Field F]

lemma vc_eq_iff (C : VariableChange F) (W : Affine F) (x y : F) :
    W.Equation (x * (C.u : F) ^ 2 + C.r) (y * (C.u : F) ^ 3 + x * C.s * (C.u : F) ^ 2 + C.t) ↔
      (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff, variableChange_def, val_inv_eq_inv_val]
  constructor <;> intro h <;> (field_simp [hu] at h ⊢; linear_combination h)

noncomputable def vcAddEquiv [DecidableEq F] (C : VariableChange F) (W : Affine F) [W.IsElliptic] :
    (C • W).toAffine.Point ≃+ W.Point := by
  let W' := (C • W).toAffine; let u : F := C.u
  let fx := fun x => x * u ^ 2 + C.r; let fy := fun x y => y * u ^ 3 + x * C.s * u ^ 2 + C.t
  let gx := fun x => (x - C.r) * u⁻¹ ^ 2; let gy := fun x y => (y - (x - C.r) * C.s - C.t) * u⁻¹ ^ 3
  have hu : u ≠ 0 := C.u.ne_zero
  have fg : ∀ x y, fx (gx x) = x ∧ fy (gx x) (gy x y) = y := fun x y => by
    dsimp [fx, fy, gx, gy]; constructor <;> (field_simp [hu]; ring)
  have gf : ∀ x y, gx (fx x) = x ∧ gy (fx x) (fy x y) = y := fun x y => by
    dsimp [fx, fy, gx, gy]; constructor <;> (field_simp [hu]; ring)
  have fyi : ∀ {x y₁ y₂}, fy x y₁ = fy x y₂ → y₁ = y₂ := fun {x _ _} h => by
    have := congrArg (gy (fx x)) h; rwa [(gf _ _).2, (gf _ _).2] at this
  have hn : ∀ x y, W.negY (fx x) (fy x y) = fy x (W'.negY x y) := fun x y => by
    simp only [W', fx, fy, u, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  have hs : ∀ {x₁ x₂ y₁ y₂}, W'.Equation x₁ y₁ → W'.Equation x₂ y₂ → ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂) →
      W.slope (fx x₁) (fx x₂) (fy x₁ y₁) (fy x₂ y₂) = u * W'.slope x₁ x₂ y₁ y₂ + C.s := by
    intro x₁ x₂ y₁ y₂ e₁ e₂ hxy
    by_cases hx : x₁ = x₂
    · subst hx; have hy : y₁ ≠ W'.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
      have h12 : y₁ = y₂ := by
        rw [equation_iff] at e₁ e₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (y₁ - y₂) * (y₁ - W'.negY x₁ y₂) = 0 by
          simp only [negY]; linear_combination e₁ - e₂)).resolve_right (nz hy))
      subst h12
      have hfy : fy x₁ y₁ ≠ W.negY (fx x₁) (fy x₁ y₁) := fun h => hy (fyi (hn x₁ y₁ ▸ h))
      rw [slope_of_Y_ne rfl hfy, slope_of_Y_ne rfl hy,
        show fy x₁ y₁ - W.negY (fx x₁) (fy x₁ y₁) = u ^ 3 * (y₁ - W'.negY x₁ y₁) by rw [hn]; dsimp [fy]; ring]
      field_simp [hu, nz hy]; simp only [W', fx, fy, u, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    · have hfx : fx x₁ ≠ fx x₂ := fun h => hx (by rw [← (gf x₁ 0).1, h, (gf x₂ 0).1])
      rw [slope_of_X_ne hfx, slope_of_X_ne hx, show fx x₁ - fx x₂ = u ^ 2 * (x₁ - x₂) by dsimp [fx]; ring]
      dsimp only [fy]; field_simp [hu, nz hx]; ring
  have hX : ∀ x₁ x₂ ℓ, W.addX (fx x₁) (fx x₂) (u * ℓ + C.s) = fx (W'.addX x₁ x₂ ℓ) := fun x₁ x₂ ℓ => by
    simp only [W', fx, u, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  have hY : ∀ x₁ x₂ y₁ ℓ, W.addY (fx x₁) (fx x₂) (fy x₁ y₁) (u * ℓ + C.s) = fy (W'.addX x₁ x₂ ℓ) (W'.addY x₁ x₂ y₁ ℓ) :=
    fun x₁ x₂ y₁ ℓ => by simp only [W', fx, fy, u, addY, negAddY, negY, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  refine
    { toFun := fun
        | .zero => .zero
        | .some x y h => .some (fx x) (fy x y)
            (W.equation_iff_nonsingular.mp ((vc_eq_iff C W x y).mpr (W'.equation_iff_nonsingular.mpr h)))
      invFun := fun
        | .zero => .zero
        | .some x y h => .some (gx x) (gy x y)
            (W'.equation_iff_nonsingular.mp ((vc_eq_iff C W (gx x) (gy x y)).mp
              (by show W.Equation (fx (gx x)) (fy (gx x) (gy x y)); rwa [(fg x y).1, (fg x y).2, W.equation_iff_nonsingular])))
      left_inv := fun | .zero => rfl | .some x y _ => by simp [(gf x y).1, (gf x y).2]
      right_inv := fun | .zero => rfl | .some x y _ => by simp [(fg x y).1, (fg x y).2]
      map_add' := fun P Q => by
        cases P with
        | zero => rfl
        | some x₁ y₁ h₁ =>
          cases Q with
          | zero => rfl
          | some x₂ y₂ h₂ =>
            by_cases hxy : x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂
            · rw [add_of_Y_eq hxy.1 hxy.2, add_of_Y_eq (congrArg fx hxy.1) (by rw [hxy.1, hxy.2, hn])]; rfl
            · have hxy' : ¬(fx x₁ = fx x₂ ∧ fy x₁ y₁ = W.negY (fx x₂) (fy x₂ y₂)) := fun ⟨a, b⟩ => by
                have hx : x₁ = x₂ := by rw [← (gf x₁ 0).1, a, (gf x₂ 0).1]
                exact hxy ⟨hx, fyi (by rw [hx, hn] at b; exact b)⟩
              rw [add_some hxy, add_some hxy', Point.some.injEq, hs h₁.left h₂.left hxy, hX, hY]; exact ⟨rfl, rfl⟩ }

lemma exists_short_model (E : Affine ℚ) [E.IsElliptic] :
    ∃ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧ Nonempty (E.Point ≃+ Pt A B ℚ) := by
  obtain ⟨C₀, _⟩ := @exists_variableChange_isShortNF ℚ _ E
    (invertibleOfNonzero (by norm_num)) (invertibleOfNonzero (by norm_num))
  let E₂ := (C₀ • E).toAffine; let d := E₂.a₄.den * E₂.a₆.den
  let C₃ : VariableChange ℚ := ⟨Units.mk0 (d : ℚ)⁻¹ (inv_ne_zero (cast_ne (Nat.mul_pos E₂.a₄.pos E₂.a₆.pos))), 0, 0, 0⟩
  let E₃ := (C₃ • E₂).toAffine
  let A := E₂.a₄.num * (E₂.a₄.den : ℤ) ^ 3 * (E₂.a₆.den : ℤ) ^ 4
  let B := E₂.a₆.num * (E₂.a₄.den : ℤ) ^ 6 * (E₂.a₆.den : ℤ) ^ 5
  have hE3 : E₃ = sc A B ℚ := by
    ext; all_goals try simp [E₃, C₃, variableChange_def]
    · rw [← Rat.num_div_den E₂.a₄]; simp [d, A]; field_simp [cast_ne E₂.a₄.pos]
    · rw [← Rat.num_div_den E₂.a₆]; simp [d, B]; field_simp [cast_ne E₂.a₆.pos]
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun h0 => E₃.coe_Δ' ▸ E₃.Δ'.ne_zero <| by
    rw [hE3]; simp only [Δ, b₂, b₄, b₆, b₈, baseChange, WeierstrassCurve.map, map_zero, eq_intCast]
    have hq : (4 : ℚ) * A ^ 3 + 27 * B ^ 2 = 0 := by exact_mod_cast h0
    linear_combination -16 * hq
  refine ⟨A, B, hΔ, ⟨?_⟩⟩
  have e : E.Point ≃+ E₃.Point := (vcAddEquiv C₀ E).symm.trans (vcAddEquiv C₃ E₂).symm; rwa [hE3] at e

end VC

section KS2

open FractionalIdeal QuotientGroup Finset

abbrev KS2Sub (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  {q : Kˣ ⧸ sqSub Kˣ // ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w ∉ S, IsSquare (w.valuation K (α : K))}

lemma isSquare_val_cubic {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    {e₁ e₂ e₃ X Y : K} (he₁ : v e₁ ≤ 1) (he₂ : v e₂ ≤ 1) (he₃ : v e₃ ≤ 1)
    (h12 : v (e₁ - e₂) = 1) (h13 : v (e₁ - e₃) = 1)
    (heq : Y ^ 2 = (X - e₁) * (X - e₂) * (X - e₃)) : IsSquare (v (X - e₁)) := by
  have hv := congrArg v heq; rw [map_pow, map_mul, map_mul] at hv
  by_cases hX : 1 < v X
  · have h : ∀ e, v e ≤ 1 → v (X - e) = v X := fun e he => by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_left (by rw [v.map_neg]; exact lt_of_le_of_lt he hX)]
    rw [h e₁ he₁, h e₂ he₂, h e₃ he₃] at hv
    have h0 : v X ≠ 0 := fun h0 => not_lt_of_ge zero_le (h0 ▸ hX)
    exact ⟨v Y / v X, by rw [h e₁ he₁, div_mul_div_comm, ← sq, ← sq, hv, sq, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero h0 h0)]⟩
  · push Not at hX
    rcases eq_or_lt_of_le ((v.map_sub X e₁).trans (max_le hX he₁)) with h1 | hlt
    · exact h1 ▸ ⟨1, by simp⟩
    · have h : ∀ e, v (e₁ - e) = 1 → v (X - e) = 1 := fun e he => by
        rw [show X - e = (X - e₁) + (e₁ - e) by ring, v.map_add_eq_of_lt_right (he.symm ▸ hlt), he]
      rw [h e₂ h12, h e₃ h13, mul_one, mul_one, sq] at hv; exact ⟨v Y, hv.symm⟩

lemma finite_support_count {K : Type} [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (Function.support fun w : HeightOneSpectrum (𝓞 K) =>
      (Associates.mk w.asIdeal).count (Associates.mk I).factors).Finite := by
  classical
  have hinj : Function.Injective (fun w : HeightOneSpectrum (𝓞 K) => Associates.mk w.asIdeal) := fun _ _ h => by
    rcases Associates.mk_eq_mk_iff_associated.mp h with ⟨u, hu⟩
    rw [(Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm, mul_one] at hu; exact HeightOneSpectrum.ext hu
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (Associates.factors_eq_top_iff_zero.not.mpr (Associates.mk_ne_zero.mpr hI))
  refine (((s.map Subtype.val).toFinset : Set _).toFinite.preimage hinj.injOn).subset fun w hw => ?_
  simp only [Function.mem_support, ne_eq, ← hs] at hw
  simp only [Set.mem_preimage, mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨_, Multiset.count_ne_zero.mp (by rwa [← Associates.count_some w.associates_irreducible]), rfl⟩

lemma finite_units_sq (K : Type) [Field K] [NumberField K] : Finite ((𝓞 K)ˣ ⧸ sqSub (𝓞 K)ˣ) := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := Additive (𝓞 K)ˣ)
  let f := Fintype.linearCombination ℤ b
  have hf : Function.Surjective f := by rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hb]
  refine of_surjective
    (fun c : Fin n → Bool => QuotientGroup.mk (s := sqSub (𝓞 K)ˣ) (toMul (f (fun i => if c i then 1 else 0)))) fun c => ?_
  obtain ⟨u, rfl⟩ := mk_surjective c; obtain ⟨v, hv⟩ := hf (ofMul u)
  let q := fun i => v i / 2; let r := fun i => v i % 2
  have hv_eq : v = (2 : ℤ) • q + r := by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q, r]; omega
  have hu : u = (toMul (f q)) ^ 2 * toMul (f r) := by
    have h1 := congrArg toMul hv.symm; rwa [toMul_ofMul, hv_eq, map_add, map_smul, toMul_add, toMul_zsmul] at h1
  refine ⟨fun i => (r i == 1), ?_⟩
  have hr : (fun i => if (r i == 1) then (1 : ℤ) else 0) = r := by
    ext i; dsimp only [r]; rcases Int.emod_two_eq_zero_or_one (v i) with h | h <;> simp [h]
  dsimp only; rw [hr, hu, QuotientGroup.eq]
  exact ⟨toMul (f q), by change (toMul (f q)) ^ 2 = _; rw [mul_left_comm, inv_mul_cancel, mul_one]⟩

lemma finite_KS2 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite (KS2Sub K S) := by
  classical
  let Pl := HeightOneSpectrum (𝓞 K); let FI := FractionalIdeal (𝓞 K)⁰ K; let pr : Pl → FI := fun w => w.asIdeal
  let J (r : S → Bool) : FI := ∏ w : S, pr w.1 ^ (if r w then (1 : ℤ) else 0)
  have hexp : ∀ m : ℤ, IsSquare (WithZero.exp m : WithZero (Multiplicative ℤ)) → Even m := fun m ⟨u, hu⟩ => by
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp (show u ≠ 0 from fun h => by simp [h] at hu)
    exact ⟨Multiplicative.toAdd a, by simpa [toAdd_mul] using congrArg Multiplicative.toAdd (WithZero.coe_injective hu)⟩
  have hrep : ∀ α : Kˣ, (∀ w ∉ S, IsSquare (w.valuation K (α : K))) → ∃ IR : FIˣ × (S → Bool),
      spanSingleton (𝓞 K)⁰ (α : K) = (IR.1 : FI) ^ 2 * J IR.2 := by
    intro α hev
    obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ (α : K); dsimp only at hnd
    have hn : n ≠ 0 := fun h => α.ne_zero (by simp [← hnd, h])
    have hd : (d : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero d.2
    let fc (a : 𝓞 K) (w : Pl) := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {a})).factors
    let e (w : Pl) : ℤ := (fc n w : ℤ) - fc d w
    let T := (finite_support_count (Ideal.span {n}) (by simp [hn])).toFinset ∪
      (finite_support_count (Ideal.span {(d : 𝓞 K)}) (by simp [hd])).toFinset ∪ S
    have hI : (∏ w ∈ T, pr w ^ (e w / 2)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun w _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot)
    refine ⟨(Units.mk0 _ hI, fun w => (e w.1 % 2 == 1)), ?_⟩
    have hf := finprod_heightOneSpectrum_factorization_principal_fraction (K := K) hn d
    rw [hnd] at hf; rw [← hf]
    have hr : ∀ w ∉ S, e w % 2 = 0 := fun w hw => by
      have hsq := hev w hw
      rw [← hnd, HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
        div_eq_mul_inv, ← WithZero.exp_neg, ← WithZero.exp_add] at hsq
      obtain ⟨k, hk⟩ := hexp _ hsq; dsimp only [e, fc]; omega
    rw [finprod_eq_prod_of_mulSupport_subset (fun w : Pl => pr w ^ e w) (s := T) fun w hw => by
      by_contra hnot; apply hw
      have h0 : ∀ {a : 𝓞 K} (ha : a ≠ 0), w ∉ (finite_support_count (Ideal.span {a}) (by simp [ha])).toFinset → fc a w = 0 :=
        fun _ h => by by_contra h'; exact h ((Set.Finite.mem_toFinset _).mpr h')
      simp only [T, mem_coe, mem_union, not_or] at hnot
      simp [e, h0 hn hnot.1.1, h0 hd hnot.1.2]]
    dsimp only [J]
    rw [prod_coe_sort S (fun w => pr w ^ (if (e w % 2 == 1) then (1 : ℤ) else 0)),
      prod_subset (s₁ := S) (s₂ := T) subset_union_right (fun w _ hnot => by simp [hr w hnot]),
      val_mk0, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun w _ => ?_
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (coeIdeal_ne_zero.mpr w.ne_bot)]; congr 1
    rcases Int.emod_two_eq_zero_or_one (e w) with h | h <;> simp [h] <;> omega
  let KS2 := KS2Sub K S
  let pk (q : KS2) := choose (mk_surjective q.1)
  have hp (q : KS2) : QuotientGroup.mk (pk q) = q.1 := choose_spec (mk_surjective q.1)
  have hq (q : KS2) := hrep (pk q) (q.2 (pk q) (hp q))
  let IR (q : KS2) := choose (hq q)
  have hf (q : KS2) : spanSingleton (𝓞 K)⁰ ((pk q : Kˣ) : K) = ((IR q).1 : FI) ^ 2 * J (IR q).2 := choose_spec (hq q)
  let PSub := (toPrincipalIdeal (𝓞 K) K).range
  have : Finite (FIˣ ⧸ PSub) := of_equiv _ (ClassGroup.equiv K).toEquiv
  let Φ : KS2 → (S → Bool) × (FIˣ ⧸ PSub) := fun q => ((IR q).2, QuotientGroup.mk (IR q).1)
  have hfib : ∀ y, Finite {q : KS2 // Φ q = y} := fun y =>
    (isEmpty_or_nonempty {q : KS2 // Φ q = y}).elim (fun _ => inferInstance) fun ⟨⟨q₀, hq₀⟩⟩ => by
    have : Finite ((𝓞 K)ˣ ⧸ sqSub (𝓞 K)ˣ) := finite_units_sq K
    let inc := Units.map (algebraMap (𝓞 K) K).toMonoidHom
    let ψ : ((𝓞 K)ˣ ⧸ sqSub (𝓞 K)ˣ) → Kˣ ⧸ sqSub Kˣ := fun u => q₀.1 *
      QuotientGroup.map _ _ inc (by rintro _ ⟨v, rfl⟩; exact ⟨inc v, by simp [powMonoidHom]⟩) u
    have hs : ∀ q : {q : KS2 // Φ q = y}, ∃ u, ψ u = q.1.1 := fun ⟨q, hq⟩ => by
      have hr : (IR q).2 = (IR q₀).2 := congrArg Prod.fst (hq.trans hq₀.symm)
      obtain ⟨β, hβ⟩ : ∃ β : Kˣ, toPrincipalIdeal (𝓞 K) K β = (IR q₀).1⁻¹ * (IR q).1 :=
        QuotientGroup.eq.mp (congrArg Prod.snd (hq₀.trans hq.symm))
      let uK := pk q * (pk q₀)⁻¹ * (β ^ 2)⁻¹
      have hsp : spanSingleton (𝓞 K)⁰ (uK : K) = 1 := by
        have hJ : J (IR q₀).2 ≠ 0 := prod_ne_zero_iff.mpr fun w _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.1.ne_bot)
        have h1 := hf q; rw [hr] at h1
        rw [show (uK : K) = (pk q : K) * (pk q₀ : K)⁻¹ * ((β : K) ^ 2)⁻¹ by simp [uK, val_inv_eq_inv_val],
          ← spanSingleton_mul_spanSingleton, ← spanSingleton_mul_spanSingleton, ← spanSingleton_inv, ← spanSingleton_inv,
          h1, hf q₀, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hJ, mul_one, ← inv_pow, ← mul_pow,
          ← val_inv_eq_inv_val, ← val_mul, mul_comm (IR q).1, ← hβ, coe_toPrincipalIdeal, spanSingleton_pow,
          mul_inv_cancel₀ (spanSingleton_ne_zero_iff.mpr (pow_ne_zero 2 β.ne_zero))]
      have hO : ∀ x : Kˣ, spanSingleton (𝓞 K)⁰ (x : K) = 1 → ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = x :=
        fun x hx => (mem_one_iff _).mp (hx ▸ mem_spanSingleton_self _ _)
      obtain ⟨uO, huO⟩ := hO uK hsp
      obtain ⟨vO, hvO⟩ := hO uK⁻¹ (by rw [val_inv_eq_inv_val, ← spanSingleton_inv, hsp, inv_one])
      have huv : uO * vO = 1 := IsFractionRing.injective (𝓞 K) K (by simp [huO, hvO, val_inv_eq_inv_val])
      let u₁ : (𝓞 K)ˣ := ⟨uO, vO, huv, mul_comm uO vO ▸ huv⟩
      refine ⟨QuotientGroup.mk u₁, ?_⟩
      dsimp only [ψ]; rw [← hp q₀, ← hp q, QuotientGroup.map_mk, ← mk_mul, QuotientGroup.eq]
      refine ⟨β, (Units.ext ?_).symm⟩
      have hu_eq : (inc u₁ : K) = uK := huO
      simp [powMonoidHom, val_inv_eq_inv_val, hu_eq, uK]; field_simp [β.ne_zero, (pk q₀).ne_zero]
    have : Finite (Set.range ψ) := Set.finite_range ψ
    exact of_injective (fun q : {q : KS2 // Φ q = y} => (⟨q.1.1, hs q⟩ : Set.range ψ))
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : Set.range ψ → _) h))
  exact of_equiv _ (Equiv.sigmaFiberEquiv Φ)

end KS2

section WeakMW

open QuotientGroup QuotientAddGroup

lemma cubic_deg_lt {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (C a * X + C b).degree < (X ^ 3 : R[X]).degree :=
  (degree_add_le _ _).trans_lt ((max_le_max (degree_C_mul_X_le _) degree_C_le).trans_lt (by simp))

lemma sc_isEll {K : Type*} [Field K] [CharZero K] {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (sc A B K).IsElliptic := by
  refine ⟨Units.mk0 (sc A B K).Δ fun h0 => hΔ ((Int.cast_eq_zero (α := K)).mp ?_), rfl⟩
  simp only [Δ, b₂, b₄, b₆, b₈, sc, baseChange, WeierstrassCurve.map, map_zero, eq_intCast] at h0
  push_cast; linear_combination -h0 / 16

lemma sc_eq {K : Type*} [Field K] {A B : ℤ} {x y : K} :
    (sc A B K).Equation x y ↔ y ^ 2 = x ^ 3 + (A : K) * x + (B : K) := by
  simp only [equation_iff, sc, baseChange, WeierstrassCurve.map, map_zero, eq_intCast]
  constructor <;> intro h <;> linear_combination h

lemma sc_negY {K : Type*} [Field K] {A B : ℤ} (x y : K) : (sc A B K).negY x y = -y := by simp [negY, sc, baseChange]
lemma sc_addX {K : Type*} [Field K] {A B : ℤ} (x₁ x₂ ℓ : K) : (sc A B K).addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by simp [addX, sc, baseChange]
lemma sc_addY {K : Type*} [Field K] {A B : ℤ} (x₁ x₂ y₁ ℓ : K) :
    (sc A B K).addY x₁ x₂ y₁ ℓ = -(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁) := by simp [addY, negAddY, negY, addX, sc, baseChange]

lemma sc_slope_self {K : Type*} [Field K] [DecidableEq K] {A B : ℤ} {x y : K} (hy : y ≠ -y) :
    (sc A B K).slope x x y y = (3 * x ^ 2 + (A : K)) / (2 * y) := by
  rw [slope_of_Y_ne rfl (by rw [sc_negY]; exact hy), sc_negY]
  simp only [sc, baseChange, WeierstrassCurve.map, map_zero, eq_intCast]; ring

noncomputable def descentMap {K : Type} [Field K] [DecidableEq K] {A B : ℤ} {e₁ e₂ e₃ : K}
    (hsum : e₁ + e₂ + e₃ = 0)
    (hpoly : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - e₁) * (x - e₂) * (x - e₃))
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) :
    Pt A B K →+ Additive (Kˣ ⧸ sqSub Kˣ) := by
  let W := sc A B K; let qmk := QuotientGroup.mk (s := sqSub Kˣ)
  have hd : (e₁ - e₂) * (e₁ - e₃) ≠ 0 := mul_ne_zero (nz h12) (nz h13)
  let φ : W.Point → Kˣ ⧸ sqSub Kˣ := fun
    | .zero => 1 | .some x _ _ => if hx : x = e₁ then qmk (Units.mk0 _ hd) else qmk (Units.mk0 (x - e₁) (nz hx))
  have hsq : ∀ {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (w : K), a * b * c = w ^ 2 →
      qmk (Units.mk0 c hc) = qmk (Units.mk0 a ha) * qmk (Units.mk0 b hb) := fun {a b c} ha hb hc w hw => by
    dsimp only [qmk]; rw [← mk_mul, QuotientGroup.eq]
    have hw0 : w ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero ha hb) hc (by rw [hw, h0, zero_pow two_ne_zero])
    refine ⟨Units.mk0 (w / c) (div_ne_zero hw0 hc), Units.ext ?_⟩
    simp [powMonoidHom, val_inv_eq_inv_val]; field_simp [hc]; linear_combination -hw
  have hn : ∀ P, φ (-P) = φ P := fun | .zero => rfl | .some _ _ _ => rfl
  have h2 : ∀ P, φ P * φ P = 1 := fun P => by
    cases P with
    | zero => exact mul_one 1
    | some x _ _ =>
      dsimp only [φ, qmk]; split_ifs <;> (rw [← mk_mul, QuotientGroup.eq_one_iff]; exact ⟨_, by rw [powMonoidHom_apply, sq]⟩)
  have hy0 : ∀ {y} (h : W.Nonsingular e₁ y), y = 0 := fun h => by have := sc_eq.mp h.left; rw [hpoly e₁] at this; simpa using this
  have he1 : ∀ {x₁ y₁ x₂ y₂} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂), x₁ = e₁ →
      φ (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = φ (.some x₁ y₁ h₁) * φ (.some x₂ y₂ h₂) := by
    intro x₁ y₁ x₂ y₂ h₁ h₂ hx1; subst x₁
    by_cases hx2 : x₂ = e₁
    · subst x₂; rw [add_of_Y_eq rfl (by rw [sc_negY, hy0 h₁, hy0 h₂, neg_zero]),
        show φ (.some e₁ y₁ h₁) = φ (.some e₁ y₂ h₂) by simp [φ], h2 (.some e₁ y₂ h₂)]
    · have hxy : ¬(e₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := fun ⟨a, _⟩ => hx2 a.symm
      rw [add_some hxy]; set x₃ := W.addX e₁ x₂ (W.slope e₁ x₂ y₁ y₂)
      have hp : (x₂ - e₁) * (x₃ - e₁) = (e₁ - e₂) * (e₁ - e₃) := by
        have hs : W.slope e₁ x₂ y₁ y₂ = y₂ / (x₂ - e₁) := by
          rw [slope_of_X_ne (Ne.symm hx2), hy0 h₁]; field_simp [nz hx2, nz (Ne.symm hx2)]; ring
        have h2y : y₂ ^ 2 = (x₂ - e₁) * (x₂ - e₂) * (x₂ - e₃) := by rw [← hpoly, ← sc_eq.mp h₂.left]
        dsimp only [x₃]; rw [sc_addX, hs]; field_simp [nz hx2]; rw [h2y, show e₃ = -(e₁ + e₂) by linear_combination hsum]; ring
      have hx3 : x₃ ≠ e₁ := fun h => hd (by rw [← hp, h, sub_self, mul_zero])
      dsimp only [φ]; rw [dif_pos rfl, dif_neg hx2, dif_neg hx3]
      exact hsq hd (nz hx2) (nz hx3) ((e₁ - e₂) * (e₁ - e₃)) (by rw [mul_assoc, hp, sq])
  have hmul : ∀ P Q, φ (P + Q) = φ P * φ Q := fun P Q => by
    cases P with
    | zero => rw [← Point.zero_def, zero_add]; exact (one_mul (φ Q)).symm
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rw [← Point.zero_def, add_zero]; exact (mul_one (φ (.some x₁ y₁ h₁))).symm
      | some x₂ y₂ h₂ =>
        by_cases hx1 : x₁ = e₁
        · exact he1 h₁ h₂ hx1
        · by_cases hx2 : x₂ = e₁
          · rw [add_comm, he1 h₂ h₁ hx2, mul_comm]
          · by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
            · rcases hxy with ⟨rfl, hy⟩
              rw [add_of_Y_eq rfl hy, show φ (.some x₁ y₁ h₁) = φ (.some x₁ y₂ h₂) by simp [φ], h2 (.some x₁ y₂ h₂)]
            · set ℓ := W.slope x₁ x₂ y₁ y₂; set x₃ := W.addX x₁ x₂ ℓ; set y₃ := W.addY x₁ x₂ y₁ ℓ
              set P₁ : W.Point := .some x₁ y₁ h₁; set P₂ : W.Point := .some x₂ y₂ h₂
              let h₃ := nonsingular_add h₁ h₂ hxy; have ha : P₁ + P₂ = .some x₃ y₃ h₃ := add_some hxy
              by_cases hx3 : x₃ = e₁
              · have h1 := he1 ((nonsingular_neg x₃ y₃).mpr h₃) h₁ hx3
                rw [show Point.some x₃ (W.negY x₃ y₃) _ = -(P₁ + P₂) by rw [ha]; rfl,
                  show -(P₁ + P₂) + P₁ = -P₂ by abel, hn, hn] at h1
                rw [← mul_one (φ (P₁ + P₂)), ← h2 P₁, ← mul_assoc, ← h1, mul_comm]
              · rw [ha]; dsimp only [P₁, P₂, φ]; rw [dif_neg hx1, dif_neg hx2, dif_neg hx3]
                refine hsq (nz hx1) (nz hx2) (nz hx3) (ℓ * (e₁ - x₁) + y₁) ?_
                have hp := congrArg (Polynomial.eval e₁) (W.addPolynomial_slope h₁.left h₂.left hxy)
                have he0 : e₁ ^ 3 + (A : K) * e₁ + (B : K) = 0 := by rw [hpoly e₁]; ring
                dsimp only [ℓ, x₃]
                simp only [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial, W,
                  baseChange, WeierstrassCurve.map, map_zero, eq_intCast,
                  eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_X, eval_C, zero_mul, add_zero] at hp ⊢
                linear_combination -hp - he0
  exact ⟨⟨fun P => ofMul (φ P), rfl⟩, fun P Q => by change ofMul (φ (P + Q)) = ofMul (φ P * φ Q); rw [hmul]⟩

lemma ker_descent_two_smul {K : Type} [Field K] [CharZero K] [DecidableEq K] {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {e₁ e₂ e₃ : K} (hsum : e₁ + e₂ + e₃ = 0)
    (he2 : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : K))
    (hpoly : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - e₁) * (x - e₂) * (x - e₃))
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (P : Pt A B K)
    (hφ1 : descentMap hsum hpoly h12 h13 P = 0)
    (hφ2 : descentMap (by linear_combination hsum) (fun x => by rw [hpoly x]; ring) h12.symm h23 P = 0) :
    ∃ Q : Pt A B K, (2 : ℕ) • Q = P := by
  let W := sc A B K; have : W.IsElliptic := sc_isEll hΔ
  cases P with
  | zero => exact ⟨0, by change (2 : ℕ) • (0 : W.Point) = 0; simp⟩
  | some x y hP =>
    have heq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by rw [← hpoly, ← sc_eq.mp hP.left]
    have hsq : ∀ {a : K} (ha : a ≠ 0), ofMul (QuotientGroup.mk (s := sqSub Kˣ) (Units.mk0 a ha)) = 0 →
        ∃ w : K, w ^ 2 = a ∧ w ≠ 0 := fun ha h0 => by
      have h1 : QuotientGroup.mk (s := sqSub Kˣ) (Units.mk0 _ ha) = 1 := h0
      rw [QuotientGroup.eq_one_iff] at h1; obtain ⟨u, hu⟩ := h1
      exact ⟨u, by simpa [powMonoidHom] using congrArg Units.val hu, u.ne_zero⟩
    have hw : ∃ a b c : K, a ^ 2 = x - e₁ ∧ b ^ 2 = x - e₂ ∧ c ^ 2 = x - e₃ ∧ a * b * c = y := by
      by_cases hx1 : x = e₁
      · subst x; have hy : y = 0 := by simpa using heq
        obtain ⟨u, hu, _⟩ := hsq (mul_ne_zero (nz h12) (nz h13)) (by simpa [descentMap] using hφ1)
        obtain ⟨b, hb, hne⟩ := hsq (nz h12) (by simpa [descentMap, dif_neg h12] using hφ2)
        exact ⟨0, b, u / b, by ring, hb, by field_simp [hne]; linear_combination hu - (e₁ - e₃) * hb, by simp [hy]⟩
      · by_cases hx2 : x = e₂
        · subst x; have hy : y = 0 := by simpa using heq
          obtain ⟨a, ha, hne⟩ := hsq (nz h12.symm) (by simpa [descentMap, dif_neg h12.symm] using hφ1)
          obtain ⟨u, hu, _⟩ := hsq (mul_ne_zero (nz h12.symm) (nz h23)) (by simpa [descentMap] using hφ2)
          exact ⟨a, 0, u / a, ha, by ring, by field_simp [hne]; linear_combination hu - (e₂ - e₃) * ha, by simp [hy]⟩
        · obtain ⟨a, ha, h1n⟩ := hsq (nz hx1) (by simpa [descentMap, dif_neg hx1] using hφ1)
          obtain ⟨b, hb, h2n⟩ := hsq (nz hx2) (by simpa [descentMap, dif_neg hx2] using hφ2)
          exact ⟨a, b, y / (a * b), ha, hb,
            by field_simp [h1n, h2n]; linear_combination heq - (x - e₂) * (x - e₃) * ha - a ^ 2 * (x - e₃) * hb,
            by field_simp [h1n, h2n]⟩
    obtain ⟨a, b, c, ha, hb, hc, habc⟩ := hw
    let xQ := a * b + a * c + b * c + x; let yQ := (a + b) * (a + c) * (b + c)
    have hns : W.Nonsingular xQ yQ := W.equation_iff_nonsingular.mp <| by
      rw [sc_eq, hpoly, show xQ - e₁ = (a + b) * (a + c) by linear_combination -ha,
        show xQ - e₂ = (b + a) * (b + c) by linear_combination -hb,
        show xQ - e₃ = (c + a) * (c + b) by linear_combination -hc]; dsimp [yQ]; ring
    have hy : yQ ≠ 0 := by
      have hne : ∀ {u v r s : K}, u ^ 2 = x - r → v ^ 2 = x - s → r ≠ s → u + v ≠ 0 :=
        fun {u v _ _} hu hv hrs h0 => hrs (by linear_combination hu - hv - (u - v) * h0)
      exact mul_ne_zero (mul_ne_zero (hne ha hb h12) (hne ha hc h13)) (hne hb hc h23)
    have hyn : yQ ≠ -yQ := fun h0 => hy (mul_left_cancel₀ two_ne_zero (by linear_combination h0))
    have hxy : ¬(xQ = xQ ∧ yQ = W.negY xQ yQ) := fun ⟨_, h⟩ => hyn (by rwa [sc_negY] at h)
    have hsl : W.slope xQ xQ yQ yQ = a + b + c := by
      rw [sc_slope_self hyn, div_eq_iff (mul_ne_zero two_ne_zero hy)]
      have h3x : 3 * x = a ^ 2 + b ^ 2 + c ^ 2 := by linear_combination hsum - ha - hb - hc
      dsimp only [xQ, yQ]; rw [← he2, show e₁ = x - a ^ 2 by linear_combination ha,
        show e₂ = x - b ^ 2 by linear_combination hb, show e₃ = x - c ^ 2 by linear_combination hc]
      linear_combination (2 * x + 2 * (a * b + a * c + b * c)) * h3x
    refine ⟨.some xQ yQ hns, ?_⟩
    rw [two_nsmul, add_some hxy, Point.some.injEq, hsl]
    have hx : (a + b + c) ^ 2 - xQ - xQ = x := by dsimp [xQ]; linear_combination ha + hb + hc - hsum
    exact ⟨by rw [sc_addX]; exact hx, by rw [sc_addY, hx]; dsimp [xQ, yQ]; linear_combination habc⟩

lemma finite_two_tors {K : Type} [Field K] [CharZero K] [DecidableEq K] {A B : ℤ} {e₁ e₂ e₃ : K}
    (hpoly : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - e₁) * (x - e₂) * (x - e₃)) :
    Finite {T : Pt A B K // (2 : ℕ) • T = 0} := by
  let f : {T : Pt A B K // (2 : ℕ) • T = 0} → Option (Fin 3) := fun ⟨T, _⟩ =>
    match T with | .zero => none | .some x _ _ => if x = e₁ then some 0 else if x = e₂ then some 1 else some 2
  refine of_injective f fun ⟨T₁, h1⟩ ⟨T₂, h2⟩ hf => ?_
  have hy0 : ∀ {x y : K} (h : (sc A B K).Nonsingular x y),
      (2 : ℕ) • Point.some x y h = 0 → y = 0 ∧ (x = e₁ ∨ x = e₂ ∨ x = e₃) := fun {x y} h ht => by
    rw [two_nsmul] at ht
    have hn : y = -y := by by_contra hne; rw [add_some (fun ⟨_, hy⟩ => hne (by rwa [sc_negY] at hy))] at ht; exact Point.some_ne_zero _ ht
    have hy : y = 0 := mul_left_cancel₀ two_ne_zero (by linear_combination hn)
    have hc : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by rw [← hpoly, ← sc_eq.mp h.left, hy, zero_pow two_ne_zero]
    simp only [mul_eq_zero, sub_eq_zero, or_assoc] at hc; exact ⟨hy, hc⟩
  cases T₁ with
  | zero => cases T₂ with | zero => rfl | some _ _ _ => dsimp [f] at hf; split_ifs at hf
  | some x₁ y₁ s1 =>
    cases T₂ with
    | zero => dsimp [f] at hf; split_ifs at hf
    | some x₂ y₂ s2 =>
      obtain ⟨hy1, hx1⟩ := hy0 s1 h1; obtain ⟨hy2, hx2⟩ := hy0 s2 h2
      have hxeq : x₁ = x₂ := by
        dsimp [f] at hf; by_cases a1 : x₁ = e₁ <;> by_cases a2 : x₂ = e₁ <;> by_cases b1 : x₁ = e₂ <;> by_cases b2 : x₂ = e₂ <;> simp_all
      exact Subtype.ext (by simp [hxeq, hy1, hy2])

lemma weak_mw_aux {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K : Type) [Field K] [DecidableEq K] [Algebra ℚ K]
    [IsSplittingField ℚ K (X ^ 3 + C (A : ℚ) * X + C (B : ℚ))] :
    Finite (Pt A B ℚ ⧸ twoSub (Pt A B ℚ)) := by
  let f : ℚ[X] := X ^ 3 + C (A : ℚ) * X + C (B : ℚ); let am := algebraMap ℚ K
  have hm : f.Monic := by simpa [f, add_assoc] using (monic_X_pow 3).add_of_left (cubic_deg_lt (A : ℚ) B)
  have hd : f.natDegree = 3 := by
    have : f.degree = (X ^ 3 : ℚ[X]).degree := by
      rw [show f = X ^ 3 + (C (A : ℚ) * X + C (B : ℚ)) by ring, degree_add_eq_left_of_degree_lt (cubic_deg_lt (A : ℚ) B)]
    rw [← natDegree_X_pow (R := ℚ) 3]; exact natDegree_eq_of_degree_eq this
  have hF : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K f
  have hC : CharZero K := charZero_of_injective_algebraMap am.injective
  have : NumberField K := @NumberField.mk K _ hC (Subsingleton.elim (inferInstance : Algebra ℚ K) DivisionRing.toRatAlgebra ▸ hF)
  have : Normal ℚ K := Normal.of_isSplittingField (F := ℚ) (E := K) f
  have : IsGalois ℚ K := ⟨⟩
  have hs : (f.map am).Splits := IsSplittingField.splits K f
  have hc : (f.map am).roots.card = 3 := by rw [← hs.natDegree_eq_card_roots, natDegree_map_eq_of_injective am.injective, hd]
  obtain ⟨l, hl⟩ := Quotient.exists_rep (f.map am).roots
  have hln : l.length = 3 := by simpa [Multiset.coe_card, hc] using congrArg Multiset.card hl
  rcases l with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨e₃, _ | _⟩⟩⟩ <;> simp at hln
  have hf : f.map am = (X - C e₁) * (X - C e₂) * (X - C e₃) := by rw [hs.eq_prod_roots_of_monic (hm.map _), ← hl]; simp [mul_assoc]
  have hp : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - e₁) * (x - e₂) * (x - e₃) := fun x => by
    simpa [f, am] using congrArg (eval x) hf
  have h1 : e₁ + e₂ + e₃ = 0 := mul_left_cancel₀ two_ne_zero (by linear_combination hp 1 + hp (-1) - 2 * hp 0)
  have h2 : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (A : K) := mul_left_cancel₀ two_ne_zero (by linear_combination hp (-1) - hp 1)
  have h3 : e₁ * e₂ * e₃ = -(B : K) := by linear_combination hp 0
  have hD : ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 = -((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : K) := by
    push_cast; rw [← h2, show (B : K) = -(e₁ * e₂ * e₃) by linear_combination h3, show e₃ = -(e₁ + e₂) by linear_combination h1]; ring
  have hDn : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := fun h0 => hΔ <| Int.cast_eq_zero.mp <| by
    rw [h0, zero_pow two_ne_zero, eq_comm, neg_eq_zero] at hD; exact hD
  have ⟨h12, h13, h23⟩ : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ :=
    ⟨fun h => hDn (by simp [h]), fun h => hDn (by simp [h]), fun h => hDn (by simp [h])⟩
  have hi : ∀ e : K, e ^ 3 + (A : K) * e + (B : K) = 0 → IsIntegral ℤ e := fun e he =>
    ⟨X ^ 3 + C A * X + C B, by simpa [add_assoc] using (monic_X_pow (R := ℤ) 3).add_of_left (cubic_deg_lt A B),
      by rw [eval₂_add, eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, eval₂_C]; simpa using he⟩
  let e₁O : 𝓞 K := ⟨e₁, hi e₁ (by rw [hp]; ring)⟩
  let e₂O : 𝓞 K := ⟨e₂, hi e₂ (by rw [hp]; ring)⟩
  let e₃O : 𝓞 K := ⟨e₃, hi e₃ (by rw [hp]; ring)⟩
  let D₀ : 𝓞 K := (e₁O - e₂O) * (e₁O - e₃O) * (e₂O - e₃O)
  have h0 : D₀ ≠ 0 := fun h => hDn (by have := congrArg (algebraMap (𝓞 K) K) h; simp only [D₀, map_zero, map_mul, map_sub] at this; exact this)
  let Pl := HeightOneSpectrum (𝓞 K); let v (w : Pl) := w.valuation K
  let S := (finite_support_count (Ideal.span {D₀}) (by simp [h0])).toFinset
  have hle (z : 𝓞 K) w : v w z ≤ 1 := w.valuation_le_one z
  have hvd : ∀ w ∉ S, v w (e₁ - e₂) = 1 ∧ v w (e₁ - e₃) = 1 ∧ v w (e₂ - e₃) = 1 := fun w hw => by
    have hk : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {D₀})).factors = 0 := by
      by_contra hne; exact hw ((Set.Finite.mem_toFinset _).mpr hne)
    have hpr : v w (e₁ - e₂) * v w (e₁ - e₃) * v w (e₂ - e₃) = 1 := by
      rw [← map_mul, ← map_mul]; change w.valuation K (algebraMap (𝓞 K) K D₀) = 1
      rw [HeightOneSpectrum.valuation_of_algebraMap, w.intValuation_if_neg h0, hk]; simp
    have eq1 : ∀ {a b : WithZero (Multiplicative ℤ)}, a ≤ 1 → b ≤ 1 → a * b = 1 → a = 1 := fun ha hb hab =>
      le_antisymm ha (le_of_not_gt fun hlt => ne_of_lt (lt_of_le_of_lt ((mul_le_mul' le_rfl hb).trans_eq (mul_one _)) hlt) hab)
    have l12 := hle (e₁O - e₂O) w; have l13 := hle (e₁O - e₃O) w; have l23 := hle (e₂O - e₃O) w
    exact ⟨eq1 l12 (mul_le_one' l13 l23) (by rwa [← mul_assoc]),
      eq1 l13 (mul_le_one' l12 l23) (by rwa [mul_left_comm, ← mul_assoc]),
      eq1 l23 (mul_le_one' l12 l13) (by rwa [mul_comm])⟩
  let qmk := QuotientGroup.mk (s := sqSub Kˣ)
  have h1' : e₂ + e₁ + e₃ = 0 := by linear_combination h1
  have hp' : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - e₂) * (x - e₁) * (x - e₃) := fun x => by rw [hp x]; ring
  let φ₁ := descentMap (K := K) h1 hp h12 h13; let φ₂ := descentMap (K := K) h1' hp' h12.symm h23
  have hm' : ∀ {a b c : K} (ha : ∀ w, v w a ≤ 1) (hb : ∀ w, v w b ≤ 1) (hc : ∀ w, v w c ≤ 1)
      (hs : a + b + c = 0) (hp' : ∀ x : K, x ^ 3 + (A : K) * x + (B : K) = (x - a) * (x - b) * (x - c))
      (hab : a ≠ b) (hac : a ≠ c) (hva : ∀ w ∉ S, v w (a - b) = 1 ∧ v w (a - c) = 1)
      (P : Pt A B K) (α : Kˣ), qmk α = toMul (descentMap hs hp' hab hac P) → ∀ w ∉ S, IsSquare (v w α) := by
    intro a b c ha hb hc hs hp' hab hac hva P α hα w hw
    have hsq : ∀ {β : Kˣ}, qmk α = qmk β → IsSquare (v w β) → IsSquare (v w α) := fun {β} hq ⟨u, hu⟩ => by
      obtain ⟨t, ht⟩ := QuotientGroup.eq.mp hq
      have h2' : (α : K) = β * ((t : K)⁻¹) ^ 2 := by
        have : α = β * t⁻¹ ^ 2 := by rw [inv_pow, ← show α⁻¹ * β = t ^ 2 from ht.symm]; group
        simpa [val_inv_eq_inv_val] using congrArg Units.val this
      exact ⟨u * (v w t)⁻¹, by rw [h2', map_mul, map_pow, map_inv₀, hu, sq]; simp only [mul_assoc, mul_left_comm]⟩
    cases P with
    | zero => exact hsq (show qmk α = qmk (1 : Kˣ) from hα) ⟨1, by simp⟩
    | some x y hP =>
      change qmk α = (if hx : x = a then qmk (Units.mk0 ((a - b) * (a - c)) _) else qmk (Units.mk0 (x - a) (nz hx))) at hα
      obtain ⟨ha1, ha2⟩ := hva w hw
      split_ifs at hα with hx
      · exact hsq hα (by rw [val_mk0, map_mul, ha1, ha2, mul_one]; exact ⟨1, by simp⟩)
      · exact hsq hα (by rw [val_mk0]; exact isSquare_val_cubic (v w) (ha w) (hb w) (hc w) ha1 ha2 (by rw [← hp', ← sc_eq.mp hP.left]))
  have hφ1 := hm' (hle e₁O) (hle e₂O) (hle e₃O) h1 hp h12 h13 (fun w hw => ⟨(hvd w hw).1, (hvd w hw).2.1⟩)
  have hφ2 := hm' (a := e₂) (b := e₁) (c := e₃) (hle e₂O) (hle e₁O) (hle e₃O) h1' hp' h12.symm h23
    (fun w hw => ⟨by rw [← neg_sub, Valuation.map_neg, (hvd w hw).1], (hvd w hw).2.2⟩)
  let twoK := twoSub (Pt A B K); let φ := φ₁.prod φ₂
  have h2K : twoK = φ.ker := by
    ext P; simp [twoK, twoSub, φ, Prod.ext_iff]
    constructor
    · rintro ⟨R, rfl⟩
      have h2z : ∀ ψ : Pt A B K →+ Additive (Kˣ ⧸ sqSub Kˣ), ψ ((2 : ℕ) • R) = 0 := fun ψ => by
        rw [map_nsmul]; apply toMul.injective; rw [toMul_nsmul, toMul_zero]
        obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (toMul (ψ R))
        rw [← hu, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨u, rfl⟩
      exact ⟨h2z φ₁, h2z φ₂⟩
    · rintro ⟨ha, hb⟩; exact ker_descent_two_smul hΔ h1 h2 hp h12 h13 h23 P ha hb
  have : Finite (KS2Sub K S) := finite_KS2 K S
  have : Finite φ.range := of_injective (fun x : φ.range =>
    ((⟨toMul x.1.1, by obtain ⟨P, hP⟩ := x.2; rw [← (Prod.ext_iff.mp hP).1]; exact hφ1 P⟩,
      ⟨toMul x.1.2, by obtain ⟨P, hP⟩ := x.2; rw [← (Prod.ext_iff.mp hP).2]; exact hφ2 P⟩) : KS2Sub K S × KS2Sub K S))
    fun _ _ h => Subtype.ext (Prod.ext (toMul.injective (congrArg (fun p => p.1.1) h)) (toMul.injective (congrArg (fun p => p.2.1) h)))
  have hK : Finite (Pt A B K ⧸ twoK) := h2K ▸ of_equiv _ (quotientKerEquivRange φ).symm.toEquiv
  let twoQ := twoSub (Pt A B ℚ); let ι : Pt A B ℚ →+ Pt A B K := Point.baseChange ℚ K
  let qm := QuotientAddGroup.map twoQ twoK ι (by rintro _ ⟨P, rfl⟩; exact ⟨ι P, (map_nsmul ι 2 P).symm⟩)
  let T2 := {T : Pt A B K // (2 : ℕ) • T = 0}
  have : Finite T2 := finite_two_tors hp
  have : Finite (K ≃ₐ[ℚ] K) := of_injective (fun σ : K ≃ₐ[ℚ] K => σ.toAlgHom) (fun _ _ h => AlgEquiv.ext (AlgHom.congr_fun h))
  have hker : Finite qm.ker := by
    have hpk : ∀ c : qm.ker, ∃ p : Pt A B ℚ × Pt A B K, QuotientAddGroup.mk p.1 = c.1 ∧ (2 : ℕ) • p.2 = ι p.1 := fun ⟨c, hc⟩ => by
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
      obtain ⟨Q, hQ⟩ := QuotientAddGroup.eq.mp (show QuotientAddGroup.mk (s := twoK) (ι P) = QuotientAddGroup.mk 0 from hc)
      exact ⟨(P, -Q), rfl, by rw [smul_neg, show (2 : ℕ) • Q = -ι P from by simpa using hQ, neg_neg]⟩
    let PQ := fun c => choose (hpk c); have hPQ := fun c => choose_spec (hpk c)
    let σp : (K ≃ₐ[ℚ] K) → Pt A B K →+ Pt A B K := fun σ => Point.map σ.toAlgHom
    refine of_injective (fun c (σ : K ≃ₐ[ℚ] K) =>
      (⟨σp σ (PQ c).2 - (PQ c).2, by rw [smul_sub, ← map_nsmul, (hPQ c).2, Point.map_baseChange, sub_self]⟩ : T2))
      fun c₁ c₂ h => ?_
    set P1 := (PQ c₁).1; set P2 := (PQ c₂).1; set Q1 := (PQ c₁).2; set Q2 := (PQ c₂).2
    have hfx : ∀ σ, σp σ (Q1 - Q2) = Q1 - Q2 := fun σ => by
      have hσ : σp σ Q1 - Q1 = σp σ Q2 - Q2 := congrArg (fun g => (g σ).1) h
      rw [map_sub, ← sub_eq_zero, ← sub_eq_zero.mpr hσ]; abel
    have hR : ∃ R : Pt A B ℚ, ι R = Q1 - Q2 := by
      cases hD : Q1 - Q2 with
      | zero => exact ⟨0, rfl⟩
      | some x y hxy =>
        have hg : ∀ z, (∀ σ : K ≃ₐ[ℚ] K, σ z = z) → ∃ z₀ : ℚ, am z₀ = z :=
          fun z hz => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) z).mpr hz
        obtain ⟨x₀, hx₀⟩ := hg x fun σ => by have := hfx σ; simp [σp, hD, Point.map_some] at this; exact this.1
        obtain ⟨y₀, hy₀⟩ := hg y fun σ => by have := hfx σ; simp [σp, hD, Point.map_some] at this; exact this.2
        have hns := ((scZ A B).baseChange_nonsingular (Algebra.ofId ℚ K).injective x₀ y₀).mp (hx₀.symm ▸ hy₀.symm ▸ hxy)
        exact ⟨.some x₀ y₀ hns, by rw [Point.map_some, Point.some.injEq]; exact ⟨hx₀, hy₀⟩⟩
    obtain ⟨R, hR⟩ := hR
    have hP : P1 - P2 = (2 : ℕ) • R := Point.map_injective (Algebra.ofId ℚ K) (by
      change ι _ = ι _; rw [map_sub, map_nsmul, hR, smul_sub, (hPQ c₁).2, (hPQ c₂).2])
    exact Subtype.ext <| by
      rw [← (hPQ c₁).1, ← (hPQ c₂).1, QuotientAddGroup.eq]
      exact ⟨-R, by change (2 : ℕ) • (-R) = -P1 + P2; rw [smul_neg, ← hP]; abel⟩
  have hfb : ∀ y, Finite {x // qm x = y} := fun y =>
    (isEmpty_or_nonempty {x // qm x = y}).elim (fun _ => inferInstance) fun ⟨⟨x₀, hx₀⟩⟩ =>
    of_injective (fun x : {x // qm x = y} => (⟨x.1 - x₀, by simp [map_sub, x.2, hx₀]⟩ : qm.ker))
      fun _ _ h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))
  exact of_equiv _ (Equiv.sigmaFiberEquiv qm)

lemma weak_mw_short {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Finite (Pt A B ℚ ⧸ twoSub (Pt A B ℚ)) := by
  classical
  let f : ℚ[X] := X ^ 3 + C (A : ℚ) * X + C (B : ℚ)
  exact @weak_mw_aux A B hΔ f.SplittingField _ _ _ (IsSplittingField.splittingField f)

end WeakMW

section HeightDescent

open Int (natAbs natAbs_mul natAbs_pow natAbs_add_le natAbs_sub_le)
open Nat (le_mul_of_pos_left le_mul_of_pos_right mul_le_mul_left mul_le_mul_right pow_le_pow_left)

@[local simp] lemma na_mul (a b : ℤ) : (a * b).natAbs = a.natAbs * b.natAbs := natAbs_mul a b
@[local simp] lemma na_pow (a : ℤ) (n : ℕ) : (a ^ n).natAbs = a.natAbs ^ n := natAbs_pow a n
@[local simp] lemma na_neg (a : ℤ) : (-a).natAbs = a.natAbs := Int.natAbs_neg a

def H {A B : ℤ} : Pt A B ℚ → ℕ | .zero => 1 | .some x _ _ => max x.num.natAbs x.den

lemma H_zero {A B : ℤ} : H (0 : Pt A B ℚ) = 1 := rfl
lemma H_some {A B : ℤ} {x y : ℚ} (h : (sc A B ℚ).Nonsingular x y) : H (.some x y h) = max x.num.natAbs x.den := rfl
lemma H_pos {A B : ℤ} (P : Pt A B ℚ) : 0 < H P := by cases P with | zero => exact zero_lt_one | some x _ _ => exact lt_of_lt_of_le x.pos (le_max_right _ _)

lemma na_add3 (a b c : ℤ) : (a + b + c).natAbs ≤ a.natAbs + b.natAbs + c.natAbs :=
  (natAbs_add_le _ _).trans (Nat.add_le_add_right (natAbs_add_le _ _) _)
lemma na_sub3 (a b c : ℤ) : (a + b - c).natAbs ≤ a.natAbs + b.natAbs + c.natAbs :=
  (natAbs_sub_le _ _).trans (Nat.add_le_add_right (natAbs_add_le _ _) _)

lemma rat_div_gcd {N D : ℤ} (hD : D ≠ 0) :
    N.natAbs = Int.gcd N D * ((N : ℚ) / (D : ℚ)).num.natAbs ∧
    D.natAbs = Int.gcd N D * ((N : ℚ) / (D : ℚ)).den := by
  set q : ℚ := (N : ℚ) / (D : ℚ)
  obtain ⟨c, hcN, hcD⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den N hD
  have hN : N.natAbs = c.natAbs * q.num.natAbs := by simpa using congrArg natAbs hcN
  have hD' : D.natAbs = c.natAbs * q.den := by simpa using congrArg natAbs hcD
  have hg : Int.gcd N D = c.natAbs := by rw [Int.gcd, hN, hD', Nat.gcd_mul_left, q.reduced, mul_one]
  exact ⟨hg.symm ▸ hN, hg.symm ▸ hD'⟩

lemma rat_h_div_le {N D : ℤ} (hD : D ≠ 0) :
    max ((N : ℚ) / (D : ℚ)).num.natAbs ((N : ℚ) / (D : ℚ)).den ≤ max N.natAbs D.natAbs := by
  obtain ⟨h1, h2⟩ := rat_div_gcd hD
  have hg : 0 < Int.gcd N D := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hD)
  exact max_le_max ((le_mul_of_pos_left _ hg).trans_eq h1.symm) ((le_mul_of_pos_left _ hg).trans_eq h2.symm)

lemma finite_H_le {A B : ℤ} (M : ℕ) : {P : Pt A B ℚ | H P ≤ M}.Finite := by
  let f : {P : Pt A B ℚ // H P ≤ M} → Option (Fin (2 * M + 1) × Fin (M + 1) × Bool) :=
    fun ⟨P, hP⟩ => match P with
      | .zero => none
      | .some x y _ =>
        have := le_trans (le_max_left _ _) hP; have := le_trans (le_max_right _ _) hP
        some (⟨(x.num + (M : ℤ)).toNat, by omega⟩, ⟨x.den, by omega⟩, decide (0 ≤ y))
  exact Set.finite_coe_iff.mp <| of_injective f fun ⟨P₁, h1⟩ ⟨P₂, h2⟩ hf => by
    cases P₁ with
    | zero => cases P₂ with | zero => rfl | some _ _ _ => simp [f] at hf
    | some x₁ y₁ s1 =>
      cases P₂ with
      | zero => simp [f] at hf
      | some x₂ y₂ s2 =>
        simp only [f, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hf
        obtain ⟨hn, hd, hb⟩ := hf
        change max _ _ ≤ M at h1 h2; have := (le_max_left _ _).trans h1; have := (le_max_left _ _).trans h2
        have hx : x₁ = x₂ := Rat.ext (by omega) hd
        have hy : y₁ = y₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp
          (show y₁ ^ 2 = y₂ ^ 2 by rw [sc_eq.mp s1.left, sc_eq.mp s2.left, hx])).elim id fun h => by
          by_cases hp : 0 ≤ y₁
          · have := decide_eq_true_iff.mp (by rw [← hb, decide_eq_true hp]); linarith
          · have := decide_eq_false_iff_not.mp (by rw [← hb, decide_eq_false hp]); linarith
        exact Subtype.ext (by simp [hx, hy])

lemma rat_coord_repr {A B : ℤ} {x y : ℚ} (h : (sc A B ℚ).Nonsingular x y) :
    ∃ (u r : ℤ) (d : ℕ), 0 < d ∧ x = (u : ℚ) / (d : ℚ) ^ 2 ∧ y = (r : ℚ) / (d : ℚ) ^ 3 ∧
      u.natAbs ≤ H (.some x y h) ∧ d ^ 2 ≤ H (.some x y h) ∧
      r.natAbs ^ 2 ≤ (1 + A.natAbs + B.natAbs) * (H (.some x y h)) ^ 3 := by
  set u := x.num; set v := x.den; set r := y.num; set s := y.den; have hvp : 0 < v := x.pos
  have hc : r ^ 2 * (v : ℤ) ^ 3 = (s : ℤ) ^ 2 * (u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3) := by
    have heq := sc_eq.mp h.left; rw [← Rat.num_div_den x, ← Rat.num_div_den y] at heq
    have hq : (r : ℚ) ^ 2 * (v : ℚ) ^ 3 = (s : ℚ) ^ 2 * ((u : ℚ) ^ 3 + A * u * v ^ 2 + B * v ^ 3) := by
      field_simp [cast_ne hvp, cast_ne y.pos] at heq; linear_combination heq
    exact_mod_cast hq
  have hn : r.natAbs ^ 2 * v ^ 3 = s ^ 2 * (u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3).natAbs := by
    simpa using congrArg natAbs hc
  have hs2 : s ^ 2 ∣ v ^ 3 := ((y.reduced.pow_left 2).pow_right 2).symm.dvd_of_dvd_mul_left ⟨_, hn⟩
  have hv3 : v ^ 3 ∣ s ^ 2 := by
    have hcp : Nat.Coprime v (u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3).natAbs :=
      Nat.coprime_of_dvd' fun p hp hpv hp2 => by
        have hpu3 : (p : ℤ) ∣ u ^ 3 := by
          rw [show u ^ 3 = (u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3) - v * (A * u * v + B * (v : ℤ) ^ 2) by ring]
          exact dvd_sub (Int.natCast_dvd.mpr hp2) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpv) _)
        exact Nat.dvd_trans (Nat.dvd_gcd (hp.dvd_of_dvd_pow (by simpa using Int.natCast_dvd.mp hpu3)) hpv) (by rw [x.reduced])
    exact (hcp.pow_left 3).dvd_of_dvd_mul_right ⟨r.natAbs ^ 2, by rw [← hn, mul_comm]⟩
  have hsv : s ^ 2 = v ^ 3 := Nat.dvd_antisymm hs2 hv3
  obtain ⟨d, hd⟩ : v ∣ s := (Nat.pow_dvd_pow_iff two_ne_zero).mp (hsv ▸ ⟨v, by ring⟩)
  have hv : v = d ^ 2 := (Nat.mul_left_cancel (pow_pos hvp 2) (by rw [← mul_pow, ← hd, hsv]; ring)).symm
  have hs : s = d ^ 3 := by rw [hd, hv]; ring
  have hdp : 0 < d := Nat.pos_of_ne_zero fun h0 => hvp.ne' (by rw [hv, h0]; norm_num)
  have hr2 : r ^ 2 = u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3 := by
    rw [show (s : ℤ) ^ 2 = (v : ℤ) ^ 3 by exact_mod_cast hsv] at hc
    exact mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hvp.ne')) (by linear_combination hc)
  set M := H (.some x y h); have huM : u.natAbs ≤ M := le_max_left _ _; have hvM : v ≤ M := le_max_right _ _
  have hr : r.natAbs ^ 2 ≤ (1 + A.natAbs + B.natAbs) * M ^ 3 := calc
    r.natAbs ^ 2 = (u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3).natAbs := by rw [← hr2, natAbs_pow]
    _ ≤ u.natAbs ^ 3 + A.natAbs * u.natAbs * v ^ 2 + B.natAbs * v ^ 3 := (na_add3 _ _ _).trans_eq (by simp)
    _ ≤ M ^ 3 + A.natAbs * M * M ^ 2 + B.natAbs * M ^ 3 := by gcongr
    _ = (1 + A.natAbs + B.natAbs) * M ^ 3 := by ring
  refine ⟨u, r, d, hdp, ?_, ?_, huM, hv ▸ hvM, hr⟩
  · rw [← Rat.num_div_den x, show (x.den : ℚ) = (d : ℚ) ^ 2 by exact_mod_cast hv]
  · rw [← Rat.num_div_den y, show (y.den : ℚ) = (d : ℚ) ^ 3 by exact_mod_cast hs]

lemma height_add_le {A B : ℤ} (Q : Pt A B ℚ) :
    ∃ C : ℕ, 0 < C ∧ ∀ P : Pt A B ℚ, H (P + Q) ≤ C * (H P) ^ 2 := by
  let W := sc A B ℚ
  cases Q with
  | zero => exact ⟨1, zero_lt_one, fun P => by change H (P + 0) ≤ _; rw [add_zero, one_mul, sq]; exact le_mul_of_pos_right _ (H_pos P)⟩
  | some x₂ y₂ h₂ =>
    obtain ⟨u₂, r₂, d₂, hd2, hx2, hy2, u2m, d2m, r2m⟩ := rat_coord_repr h₂
    set M₂ := H (.some x₂ y₂ h₂); set aA := A.natAbs; set bB := B.natAbs; set K := 1 + aA + bB
    have hK : 0 < K := by omega
    let C₀ := max (max M₂ (H ((2 : ℕ) • Point.some x₂ y₂ h₂))) (6 * K ^ 2 * M₂ ^ 2)
    have hC0 : 0 < C₀ := lt_of_lt_of_le (H_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
    refine ⟨C₀, hC0, fun P => ?_⟩
    cases P with
    | zero =>
      change H (0 + Point.some x₂ y₂ h₂) ≤ C₀ * 1 ^ 2; rw [zero_add, one_pow, mul_one]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    | some x₁ y₁ h₁ =>
      set M₁ := H (.some x₁ y₁ h₁); have hM1 : 1 ≤ M₁ ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (H_pos _).ne')
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [add_of_Y_eq hxy.1 hxy.2, H_zero]
        exact (Nat.one_le_of_lt hC0).trans (le_mul_of_pos_right C₀ hM1)
      · by_cases hx : x₁ = x₂
        · have hy : y₁ = y₂ := (sq_eq_sq_iff_eq_or_eq_neg.mp
            (show y₁ ^ 2 = y₂ ^ 2 by rw [sc_eq.mp h₁.left, sc_eq.mp h₂.left, hx])).resolve_right
            fun h => hxy ⟨hx, by rw [sc_negY]; exact h⟩
          rw [show Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ by simp [hx, hy], ← two_nsmul]
          calc H ((2 : ℕ) • Point.some x₂ y₂ h₂) ≤ C₀ * 1 := by rw [mul_one]; exact le_trans (le_max_right _ _) (le_max_left _ _)
            _ ≤ C₀ * M₁ ^ 2 := mul_le_mul_left _ hM1
        · obtain ⟨u₁, r₁, d₁, hd1, hx1, hy1, u1m, d1m, r1m⟩ := rat_coord_repr h₁
          set x₃ := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂); set M := M₁ * M₂
          rw [add_some (W := sc A B ℚ) hxy, H_some]
          let a := u₁ * u₂ + A * (d₁ : ℤ) ^ 2 * (d₂ : ℤ) ^ 2
          let b := u₁ * (d₂ : ℤ) ^ 2 + u₂ * (d₁ : ℤ) ^ 2
          let N := a * b + 2 * B * (d₁ : ℤ) ^ 4 * (d₂ : ℤ) ^ 4 - 2 * (r₁ * d₁) * (r₂ * d₂)
          let D := (u₁ * (d₂ : ℤ) ^ 2 - u₂ * (d₁ : ℤ) ^ 2) ^ 2
          have hD' : (u₁ : ℚ) * d₂ ^ 2 - u₂ * d₁ ^ 2 ≠ 0 := fun h0 => hx <| by
            rw [hx1, hx2]; field_simp [cast_ne hd1, cast_ne hd2]; linear_combination h0
          have hDn : D ≠ 0 := pow_ne_zero 2 fun h0 => hD' (by exact_mod_cast h0)
          have hx3 : x₃ = (N : ℚ) / D := by
            have hs : x₃ = ((x₁ * x₂ + A) * (x₁ + x₂) + 2 * B - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2 := by
              dsimp only [x₃]; rw [sc_addX, slope_of_X_ne hx]; field_simp [nz hx]; linear_combination sc_eq.mp h₁.left + sc_eq.mp h₂.left
            rw [hs, hx1, hx2, hy1, hy2]
            have hsb : (u₁ : ℚ) / d₁ ^ 2 - u₂ / d₂ ^ 2 ≠ 0 := by rw [← hx1, ← hx2]; exact nz hx
            dsimp only [N, D, a, b]; push_cast; field_simp [cast_ne hd1, cast_ne hd2, hD', hsb]
          have hK2 := Nat.le_self_pow two_ne_zero K
          have hrd : ∀ {r : ℤ} {d L : ℕ}, r.natAbs ^ 2 ≤ K * L ^ 3 → d ^ 2 ≤ L → r.natAbs * d ≤ K * L ^ 2 :=
            fun {r d L} hr hd => (Nat.pow_le_pow_iff_left two_ne_zero).mp <| calc
              (r.natAbs * d) ^ 2 = r.natAbs ^ 2 * d ^ 2 := by ring
              _ ≤ (K * L ^ 3) * L := by gcongr
              _ ≤ (K * L ^ 2) ^ 2 := by rw [show K * L ^ 3 * L = K * L ^ 4 by ring, show (K * L ^ 2) ^ 2 = K ^ 2 * L ^ 4 by ring]; gcongr
          have ha : a.natAbs ≤ K * M := calc
            a.natAbs ≤ u₁.natAbs * u₂.natAbs + aA * d₁ ^ 2 * d₂ ^ 2 := (natAbs_add_le _ _).trans_eq (by simp [aA])
            _ ≤ (1 + aA) * M := by rw [show (1 + aA) * M = M₁ * M₂ + aA * M₁ * M₂ by dsimp [M]; ring]; gcongr
            _ ≤ K * M := by gcongr; exact Nat.le_add_right _ _
          have hb : b.natAbs ≤ 2 * M := calc
            b.natAbs ≤ u₁.natAbs * d₂ ^ 2 + u₂.natAbs * d₁ ^ 2 := (natAbs_add_le _ _).trans_eq (by simp)
            _ ≤ 2 * M := by rw [show 2 * M = M₁ * M₂ + M₂ * M₁ by dsimp [M]; ring]; gcongr
          have d14 : d₁ ^ 4 ≤ M₁ ^ 2 := by simpa [← pow_mul] using pow_le_pow_left d1m 2
          have d24 : d₂ ^ 4 ≤ M₂ ^ 2 := by simpa [← pow_mul] using pow_le_pow_left d2m 2
          have hB : bB ≤ K ^ 2 := le_trans (Nat.le_add_left _ _) hK2
          have hr1' := hrd r1m d1m; have hr2' := hrd r2m d2m
          have hN : N.natAbs ≤ 6 * K ^ 2 * M ^ 2 := calc
            N.natAbs ≤ a.natAbs * b.natAbs + 2 * bB * d₁ ^ 4 * d₂ ^ 4 + 2 * (r₁.natAbs * d₁) * (r₂.natAbs * d₂) :=
                (na_sub3 _ _ _).trans_eq (by simp [bB])
            _ ≤ (K * M) * (2 * M) + 2 * K ^ 2 * M₁ ^ 2 * M₂ ^ 2 + 2 * (K * M₁ ^ 2) * (K * M₂ ^ 2) := by gcongr
            _ = 2 * K * M ^ 2 + 4 * K ^ 2 * M ^ 2 := by dsimp [M]; ring
            _ ≤ 6 * K ^ 2 * M ^ 2 := by rw [show 6 * K ^ 2 * M ^ 2 = 2 * K ^ 2 * M ^ 2 + 4 * K ^ 2 * M ^ 2 by ring]; gcongr
          have hD : D.natAbs ≤ 6 * K ^ 2 * M ^ 2 := calc
            D.natAbs = (u₁ * (d₂ : ℤ) ^ 2 - u₂ * (d₁ : ℤ) ^ 2).natAbs ^ 2 := natAbs_pow _ 2
            _ ≤ (2 * M) ^ 2 := by
                gcongr; exact (natAbs_sub_le _ _).trans <| by
                  simp only [na_mul, na_pow, Int.natAbs_natCast]; rw [show 2 * M = M₁ * M₂ + M₂ * M₁ by dsimp [M]; ring]; gcongr
            _ ≤ (6 * K ^ 2) * M ^ 2 := by rw [show (2 * M) ^ 2 = 4 * M ^ 2 by ring]; gcongr; clear * - hK; nlinarith
          have hC : 6 * K ^ 2 * M ^ 2 ≤ C₀ * M₁ ^ 2 := by
            rw [show 6 * K ^ 2 * M ^ 2 = (6 * K ^ 2 * M₂ ^ 2) * M₁ ^ 2 by dsimp [M]; ring]; exact mul_le_mul_right _ (le_max_right _ _)
          exact (hx3 ▸ rat_h_div_le hDn).trans ((max_le hN hD).trans hC)

lemma height_two_ge {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ P : Pt A B ℚ, (H P) ^ 4 ≤ C * H ((2 : ℕ) • P) := by
  let W := sc A B ℚ; set aA := A.natAbs; set bB := B.natAbs; set K := 1 + aA + bB
  set Δ : ℤ := 4 * A ^ 3 + 27 * B ^ 2; set D4 := (4 * Δ).natAbs
  have hK : 0 < K := by omega
  have h4K : 0 < 4 * K := by omega
  have hD : 0 < D4 := Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) hΔ)
  let C₂ := max (K ^ 4) (max (63 * 4 ^ 7 * K ^ 8) (2 * D4))
  have hC2 : 0 < C₂ := lt_of_lt_of_le (pow_pos hK 4) (le_max_left _ _)
  refine ⟨C₂, hC2, fun P => ?_⟩
  cases P with
  | zero =>
    change 1 ^ 4 ≤ C₂ * H ((2 : ℕ) • (0 : W.Point))
    rw [nsmul_zero, H_zero, one_pow, mul_one]; exact hC2
  | some x y hP =>
    set u := x.num; set v := x.den; set ua := u.natAbs; set M := H (.some x y hP)
    have huM : ua ≤ M := le_max_left _ _; have hvM : v ≤ M := le_max_right _ _; have heq := sc_eq.mp hP.left
    by_cases hy0 : y = 0
    · rw [two_nsmul, add_of_Y_eq rfl (by rw [sc_negY, hy0, neg_zero]), H_zero, mul_one]
      have hc : u ^ 3 + A * u * (v : ℤ) ^ 2 + B * (v : ℤ) ^ 3 = 0 := by
        rw [hy0, zero_pow two_ne_zero, ← Rat.num_div_den x] at heq
        have hq : (u : ℚ) ^ 3 + A * u * v ^ 2 + B * v ^ 3 = 0 := by field_simp [cast_ne x.pos] at heq; linear_combination -heq
        exact_mod_cast hq
      have hv1 : v = 1 := Nat.dvd_one.mp ((x.reduced.pow_left 3).symm.dvd_of_dvd_mul_left (by
        rw [mul_one]; simpa using Int.natCast_dvd.mp (show (v : ℤ) ∣ u ^ 3 from ⟨-(A * u * v + B * (v : ℤ) ^ 2), by linear_combination hc⟩)))
      have huK : ua ≤ K := by
        have hu3 : u ^ 3 = -(A * u + B) := by rw [hv1] at hc; push_cast at hc; linear_combination hc
        have hle : ua ^ 3 ≤ aA * ua + bB := by
          rw [show ua ^ 3 = (u ^ 3).natAbs from (natAbs_pow u 3).symm, hu3, Int.natAbs_neg]; simpa [aA, ua, bB] using natAbs_add_le (A * u) B
        by_contra hgt; push Not at hgt; clear * - hle hgt; dsimp [K] at hgt
        have : 1 ≤ ua := by omega
        have : ua ^ 2 ≤ ua ^ 3 := by nlinarith
        nlinarith
      exact (pow_le_pow_left (max_le huK (by change v ≤ K; rw [hv1]; exact hK)) 4).trans (le_max_left _ _)
    · have hxy : ¬(x = x ∧ y = W.negY x y) := fun ⟨_, h⟩ => hy0 (by rw [sc_negY] at h; linarith)
      set x₂ := W.addX x x (W.slope x x y y)
      rw [two_nsmul, add_some (W := sc A B ℚ) hxy, H_some]
      set H2 := max x₂.num.natAbs x₂.den
      let F := u ^ 4 - 2 * A * u ^ 2 * (v : ℤ) ^ 2 - 8 * B * u * (v : ℤ) ^ 3 + A ^ 2 * (v : ℤ) ^ 4
      let G := 4 * u ^ 3 * v + 4 * A * u * (v : ℤ) ^ 3 + 4 * B * (v : ℤ) ^ 4
      let P₁ := 4 * (v : ℤ) * (3 * u ^ 2 + 4 * A * (v : ℤ) ^ 2)
      let P₂ := -3 * u ^ 3 + 5 * A * u * (v : ℤ) ^ 2 + 27 * B * (v : ℤ) ^ 3
      have hvq : (v : ℚ) ≠ 0 := cast_ne x.pos; have hx : x = (u : ℚ) / v := (Rat.num_div_den x).symm
      have h4y : (4 : ℚ) * y ^ 2 = (G : ℚ) / v ^ 4 := by rw [heq, hx]; dsimp [G]; push_cast; field_simp [hvq]
      have hGn : G ≠ 0 := fun h0 => hy0 (sq_eq_zero_iff.mp (by rw [h0, Int.cast_zero, zero_div] at h4y; linarith))
      have hx2 : x₂ = (F : ℚ) / G := by
        dsimp only [x₂]; rw [sc_addX, sc_slope_self (fun h => hy0 (by linarith))]
        have hs : ((3 * x ^ 2 + A) / (2 * y)) ^ 2 - x - x = (x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2) / (4 * y ^ 2) := by
          field_simp [hy0]; linear_combination -32 * x * heq
        rw [hs, h4y, hx]; dsimp [F]; push_cast; field_simp [hvq, Int.cast_ne_zero.mpr hGn]
      have hres : P₁ * F + P₂ * G = (4 * Δ) * (v : ℤ) ^ 7 := by dsimp [P₁, P₂, F, G, Δ]; ring
      have hg : Int.gcd F G ∣ D4 := by
        set g := Int.gcd F G
        have hgv : (g : ℤ) ∣ (4 * Δ) * (v : ℤ) ^ 7 := by
          rw [← hres]; exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left F G) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right F G) _)
        have hcp : Nat.Coprime g v := Nat.coprime_of_dvd' fun p hp hpg hpv => by
          have hpu4 : (p : ℤ) ∣ u ^ 4 := by
            rw [show u ^ 4 = F + v * (2 * A * u ^ 2 * v + 8 * B * u * (v : ℤ) ^ 2 - A ^ 2 * (v : ℤ) ^ 3) by dsimp [F]; ring]
            exact dvd_add (dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (Int.gcd_dvd_left F G))
              (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpv) _)
          exact Nat.dvd_trans (Nat.dvd_gcd (hp.dvd_of_dvd_pow (by simpa using Int.natCast_dvd.mp hpu4)) hpv) (by rw [x.reduced])
        exact (hcp.pow_right 7).dvd_of_dvd_mul_right (by simpa [D4] using Int.natCast_dvd.mp hgv)
      have hgl := Nat.le_of_dvd hD hg; obtain ⟨hFeq, hGeq⟩ := rat_div_gcd hGn
      have hF : F.natAbs ≤ D4 * H2 := hFeq ▸ Nat.mul_le_mul hgl (hx2 ▸ le_max_left _ _)
      have hG : G.natAbs ≤ D4 * H2 := hGeq ▸ Nat.mul_le_mul hgl (hx2 ▸ le_max_right _ _)
      have hv7 : v ^ 7 ≤ 63 * K * M ^ 3 * H2 := by
        have p1 : P₁.natAbs ≤ 28 * K * M ^ 3 := calc
          P₁.natAbs = 4 * v * (3 * u ^ 2 + 4 * A * (v : ℤ) ^ 2).natAbs := by simp [P₁]
          _ ≤ 4 * M * (3 * ua ^ 2 + 4 * aA * v ^ 2) := by gcongr; exact (natAbs_add_le _ _).trans_eq (by simp [ua, aA])
          _ ≤ 4 * (3 + 4 * aA) * M ^ 3 := by rw [show 4 * (3 + 4 * aA) * M ^ 3 = 4 * M * (3 * M ^ 2 + 4 * aA * M ^ 2) by ring]; gcongr
          _ ≤ 28 * K * M ^ 3 := by rw [show 28 * K = 4 * (7 * K) by ring]; gcongr; clear * -; omega
        have p2 : P₂.natAbs ≤ 35 * K * M ^ 3 := calc
          P₂.natAbs ≤ 3 * ua ^ 3 + 5 * aA * ua * v ^ 2 + 27 * bB * v ^ 3 := (na_add3 _ _ _).trans_eq (by simp [ua, aA, bB])
          _ ≤ (3 + 5 * aA + 27 * bB) * M ^ 3 := by rw [show (3 + 5 * aA + 27 * bB) * M ^ 3 = 3 * M ^ 3 + 5 * aA * M * M ^ 2 + 27 * bB * M ^ 3 by ring]; gcongr
          _ ≤ 35 * K * M ^ 3 := by gcongr; clear * -; omega
        have ht : D4 * v ^ 7 ≤ D4 * (63 * K * M ^ 3 * H2) := calc
          D4 * v ^ 7 = ((4 * Δ) * (v : ℤ) ^ 7).natAbs := by simp [D4]
          _ ≤ P₁.natAbs * F.natAbs + P₂.natAbs * G.natAbs := by rw [← hres]; simpa using natAbs_add_le (P₁ * F) (P₂ * G)
          _ ≤ (28 * K * M ^ 3) * (D4 * H2) + (35 * K * M ^ 3) * (D4 * H2) := by gcongr
          _ = D4 * (63 * K * M ^ 3 * H2) := by ring
        exact le_of_mul_le_mul_left ht hD
      by_cases hcs : ua ≤ 4 * K * v
      · have hMv : M ≤ 4 * K * v := max_le hcs (le_mul_of_pos_left v h4K)
        have hM7 : M ^ 3 * M ^ 4 ≤ M ^ 3 * (63 * 4 ^ 7 * K ^ 8 * H2) := calc
          M ^ 3 * M ^ 4 = M ^ 7 := by ring
          _ ≤ (4 * K * v) ^ 7 := by gcongr
          _ ≤ M ^ 3 * (63 * 4 ^ 7 * K ^ 8 * H2) := by
              rw [show (4 * K * v) ^ 7 = 4 ^ 7 * K ^ 7 * v ^ 7 by ring,
                show M ^ 3 * (63 * 4 ^ 7 * K ^ 8 * H2) = 4 ^ 7 * K ^ 7 * (63 * K * M ^ 3 * H2) by ring]; gcongr
        exact (le_of_mul_le_mul_left hM7 (pow_pos (H_pos _) 3)).trans
          (mul_le_mul_right H2 (le_trans (le_max_left _ _) (le_max_right _ _)))
      · push Not at hcs
        set t := K * v; set T := 2 * aA * ua ^ 2 * v ^ 2 + 8 * bB * ua * v ^ 3 + aA ^ 2 * v ^ 4
        have h4t : 4 * t ≤ ua := le_of_lt (by simpa [t, mul_assoc] using hcs)
        have hvt : v ≤ t := le_mul_of_pos_left v hK
        have hAv : aA * v ≤ t := mul_le_mul_right v (by clear * -; omega)
        have hBv : bB * v ≤ t := mul_le_mul_right v (by clear * -; omega)
        have h4 : 4 * (2 * T) ≤ 4 * ua ^ 4 := calc
          4 * (2 * T) = 16 * (aA * v) * v * ua ^ 2 + 64 * (bB * v) * v ^ 2 * ua + 8 * (aA * v) ^ 2 * v ^ 2 := by dsimp [T]; ring
          _ ≤ (4 * t) ^ 2 * ua ^ 2 + (4 * t) ^ 3 * ua + (4 * t) ^ 4 := by
              rw [show (4 * t) ^ 2 = 16 * t * t by ring, show (4 * t) ^ 3 = 64 * t * t ^ 2 by ring,
                show (4 * t) ^ 4 = 256 * t ^ 2 * t ^ 2 by ring]; gcongr; decide
          _ ≤ ua ^ 2 * ua ^ 2 + ua ^ 3 * ua + ua ^ 4 := by gcongr
          _ ≤ 4 * ua ^ 4 := by rw [show ua ^ 2 * ua ^ 2 + ua ^ 3 * ua + ua ^ 4 = 3 * ua ^ 4 by ring]; clear * -; omega
        have htl := le_of_mul_le_mul_left h4 (by omega)
        have hu4 : ua ^ 4 ≤ F.natAbs + T := by
          have h1 := (natAbs_add_le F _).trans
            (Nat.add_le_add_left (na_sub3 (2 * A * u ^ 2 * (v : ℤ) ^ 2) (8 * B * u * (v : ℤ) ^ 3) (A ^ 2 * (v : ℤ) ^ 4)) _)
          rw [show F + (2 * A * u ^ 2 * (v : ℤ) ^ 2 + 8 * B * u * (v : ℤ) ^ 3 - A ^ 2 * (v : ℤ) ^ 4) = u ^ 4 by dsimp [F]; ring] at h1
          simpa [ua, aA, bB, T] using h1
        have hM : M = ua := max_eq_left (le_trans (le_mul_of_pos_left v h4K) (le_of_lt hcs))
        have hM4 : M ^ 4 ≤ 2 * F.natAbs := by rw [hM]; clear * - htl hu4; omega
        calc M ^ 4 ≤ (2 * D4) * H2 := by rw [mul_assoc]; exact hM4.trans (by gcongr)
          _ ≤ C₂ * H2 := mul_le_mul_right H2 (le_trans (le_max_right _ _) (le_max_right _ _))

lemma mordell_weil_short {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Module.Finite ℤ (Pt A B ℚ) := by
  classical
  let G := Pt A B ℚ; let QG := G ⧸ twoSub G
  have : Finite QG := weak_mw_short hΔ; let ft : Fintype QG := Fintype.ofFinite _
  let pk (c : QG) := choose (QuotientAddGroup.mk_surjective c)
  let R := (@Finset.univ _ ft).image pk
  have hR : ∀ P : G, ∃ r ∈ R, ∃ Q : G, P = r + (2 : ℕ) • Q := fun P => by
    let c := QuotientAddGroup.mk (s := twoSub G) P
    obtain ⟨Q, hQ⟩ := QuotientAddGroup.eq.mp (choose_spec (QuotientAddGroup.mk_surjective c))
    exact ⟨pk c, Finset.mem_image_of_mem _ (@Finset.mem_univ _ ft c), Q,
      by have : -pk c + P = (2 : ℕ) • Q := hQ.symm; rw [← this]; abel⟩
  let cf (r : G) := choose (height_add_le (-r))
  have hcf (r P : G) : H (P + (-r)) ≤ cf r * (H P) ^ 2 := (choose_spec (height_add_le (-r))).2 P
  let C₁ := max 1 (R.sup cf); obtain ⟨C₂, _, hC2⟩ := height_two_ge hΔ
  let B₀ := max 1 (C₁ * C₂); let S₀ := R ∪ (finite_H_le B₀).toFinset
  refine ⟨⟨S₀, eq_top_iff.mpr fun P _ => ?_⟩⟩
  suffices ∀ n, ∀ P : G, H P = n → P ∈ Submodule.span ℤ (S₀ : Set G) from this (H P) P rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P hn
    by_cases hle : H P ≤ B₀
    · exact Submodule.subset_span (by simp [S₀]; right; exact hle)
    · push Not at hle; obtain ⟨r, hrR, Q, hQ⟩ := hR P
      have hQ4 : (H Q) ^ 4 < (H P) ^ 4 := by
        have h1 : (H Q) ^ 4 ≤ C₂ * H (P + (-r)) := by rw [← show (2 : ℕ) • Q = P + (-r) by rw [hQ]; abel]; exact hC2 Q
        have hP := H_pos P
        calc (H Q) ^ 4 ≤ C₂ * (cf r * (H P) ^ 2) := h1.trans (mul_le_mul_left _ (hcf r P))
          _ ≤ B₀ * (H P) ^ 2 := by
              rw [← mul_assoc, mul_comm C₂]; gcongr
              exact (mul_le_mul_right C₂ (le_trans (Finset.le_sup (f := cf) hrR) (le_max_right _ _))).trans (le_max_right _ _)
          _ < (H P) * (H P) ^ 2 := Nat.mul_lt_mul_of_pos_right hle (pow_pos hP 2)
          _ ≤ (H P) ^ 4 := by rw [show (H P) ^ 4 = (H P) * (H P) ^ 2 * H P by ring]; exact le_mul_of_pos_right _ hP
      have hQl : H Q < n := hn ▸ (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp hQ4
      rw [hQ, show (2 : ℕ) • Q = (2 : ℤ) • Q from rfl]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp [S₀, hrR])) (Submodule.smul_mem _ (2 : ℤ) (ih (H Q) hQl Q rfl))

end HeightDescent

theorem mordell_weil_rat (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    Module.Finite ℤ E.Point := by
  obtain ⟨A, B, hΔ, ⟨e⟩⟩ := exists_short_model E
  have : Module.Finite ℤ (Pt A B ℚ) := mordell_weil_short hΔ
  exact Module.Finite.equiv e.symm.toIntLinearEquiv

end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1.H1 := by
  intro E a ha
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne_zero
  have : (E.quadraticTwist (a : ℤ)).IsElliptic := E.isElliptic_quadraticTwist ha0
  exact OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H1.mordell_weil_rat (E.quadraticTwist (a : ℤ))
