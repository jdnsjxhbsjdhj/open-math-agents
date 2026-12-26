import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Tactic.Choose

/-! Kummer characters and their cube classes under two involutions. -/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H1

open scoped BigOperators

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private abbrev inc : Kˣ →* Lˣ := Units.map (algebraMap K L).toMonoidHom

private lemma inc_injective : Function.Injective (inc (K := K) (L := L)) :=
  Units.map_injective (algebraMap K L).injective

private abbrev act (g : L ≃ₐ[K] L) : Lˣ →* Lˣ :=
  Units.map g.toRingEquiv.toMonoidHom

private lemma act_inc (g : L ≃ₐ[K] L) (a : Kˣ) :
    act g (inc a) = inc a := by
  apply Units.ext
  exact g.commutes (a : K)

variable [FiniteDimensional K L] [IsGalois K L]

private lemma descend (y : Lˣ) (hy : ∀ g : L ≃ₐ[K] L, act g y = y) :
    ∃ x : Kˣ, inc x = y := by
  obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (y : L)).mpr
    (fun g => congrArg Units.val (hy g))
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact y.ne_zero (by simpa using hx.symm)
  exact ⟨Units.mk0 x hx0, Units.ext hx⟩

private lemma eigenunit (χ : (L ≃ₐ[K] L) →* Kˣ) :
    ∃ y : Lˣ, ∀ g : L ≃ₐ[K] L, act g y = inc (χ g) * y := by
  classical
  let : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let b := IsGalois.normalBasis K L
  let y : L := ∑ t, ((χ t)⁻¹ : Kˣ).val • b t
  have hy : y ≠ 0 := by
    intro h
    have hh := congrArg (fun x => b.repr x 1) h
    simp [y, Module.Basis.repr_self, Finsupp.single_apply] at hh
  refine ⟨Units.mk0 y hy, fun g => Units.ext ?_⟩
  change g y = algebraMap K L (χ g : K) * y
  rw [← Algebra.smul_def]
  change g.toLinearEquiv.toLinearMap y = _
  simp only [y, map_sum, map_smul, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun t => ?_)
  change ((χ t)⁻¹ : Kˣ).val • g (b t) =
    (χ g : K) • ((χ (g * t))⁻¹ : Kˣ).val • b (g * t)
  have hb : g (b t) = b (g * t) := by
    dsimp [b]
    rw [IsGalois.normalBasis_apply (L := L) (g * t),
      IsGalois.normalBasis_apply (L := L) t]
    rfl
  have hc : χ g * (χ (g * t))⁻¹ = (χ t)⁻¹ := by
    rw [χ.map_mul, mul_inv_rev, ← mul_assoc, mul_comm (χ g) (χ t)⁻¹,
      mul_assoc, mul_inv_cancel, mul_one]
  rw [hb, smul_smul, ← Units.val_mul, hc]

private abbrev Cubes (K : Type) [Field K] : Subgroup Kˣ :=
  (powMonoidHom 3 : Kˣ →* Kˣ).range

private lemma same_class {x z : Kˣ} {y w : Lˣ}
    (hx : y ^ 3 = inc x) (hz : w ^ 3 = inc z)
    (χ : (L ≃ₐ[K] L) → Kˣ)
    (hy : ∀ g, act g y = inc (χ g) * y)
    (hw : ∀ g, act g w = inc (χ g) * w) :
    (x : Kˣ ⧸ Cubes K) = z := by
  obtain ⟨t, ht⟩ := descend (y / w) (fun g => by
    rw [map_div, hy, hw, mul_div_mul_left_eq_div])
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨t, inc_injective (L := L) ?_⟩
  change inc (t ^ 3) = inc (x / z)
  rw [map_pow, ht, div_pow, hx, hz, map_div]

omit [FiniteDimensional K L] [IsGalois K L] in
private lemma same_character {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {x z : Kˣ} {y w : Lˣ} (hx : y ^ 3 = inc x) (hz : w ^ 3 = inc z)
    (χ ψ : (L ≃ₐ[K] L) →* Kˣ)
    (hy : ∀ g, act g y = inc (χ g) * y)
    (hw : ∀ g, act g w = inc (ψ g) * w)
    (he : (x : Kˣ ⧸ Cubes K) = z) : χ = ψ := by
  obtain ⟨t, ht⟩ := QuotientGroup.eq_iff_div_mem.mp he
  change t ^ 3 = x / z at ht
  let r : Lˣ := y / (inc t * w)
  have hr : (r : L) ^ 3 = 1 := by
    have h : r ^ 3 = 1 := by
      dsimp [r]
      rw [div_pow, mul_pow, hx, hz, ← map_pow, ht, ← map_mul, div_mul_cancel]
      simp
    exact congrArg Units.val h
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) 3 :=
    hζ.map_of_injective (algebraMap K L).injective
  obtain ⟨n, _, hn⟩ := hζL.eq_pow_of_pow_eq_one hr
  have hfix (g : L ≃ₐ[K] L) : act g r = r := by
    apply Units.ext
    change g (r : L) = (r : L)
    rw [← hn, map_pow, g.commutes]
  have hmul : y = r * (inc t * w) := by
    dsimp [r]
    rw [div_mul_cancel]
  apply MonoidHom.ext
  intro g
  apply inc_injective (L := L)
  apply mul_right_cancel (b := y)
  rw [← hy, hmul, map_mul, map_mul, hfix, act_inc, hw]
  ac_rfl

private abbrev onUnits {F : Type} [Field F] (ρ : F ≃+* F) : Fˣ →* Fˣ :=
  Units.map ρ.toMonoidHom

private lemma root_action {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    (ρ : K ≃+* K) (a : Kˣ) (ha : a ^ 3 = 1) (inverse : Bool)
    (hρ : ρ ζ = if inverse then ζ⁻¹ else ζ) :
    onUnits ρ a = if inverse then a⁻¹ else a := by
  obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one (congrArg Units.val ha)
  cases inverse
  · simp only [Bool.false_eq_true, ↓reduceIte] at hρ ⊢
    apply Units.ext
    change ρ (a : K) = (a : K)
    rw [← hj, map_pow, hρ]
  · simp only [↓reduceIte] at hρ ⊢
    apply Units.ext
    rw [Units.val_inv_eq_inv_val]
    change ρ (a : K) = (a : K)⁻¹
    rw [← hj, map_pow, hρ, inv_pow]

omit [FiniteDimensional K L] [IsGalois K L] in
private lemma transport {x : Kˣ} {y : Lˣ} (hx : y ^ 3 = inc x)
    (χ : (L ≃ₐ[K] L) →* Kˣ)
    (hy : ∀ g, act g y = inc (χ g) * y)
    (ρ : K ≃+* K) (ρL : L ≃+* L)
    (hρL : ∀ a : K, ρL (algebraMap K L a) = algebraMap K L (ρ a))
    (e : (L ≃ₐ[K] L) → (L ≃ₐ[K] L))
    (he : ∀ g (z : L), ρL (e g z) = g (ρL z)) :
    (onUnits ρL y) ^ 3 = inc (onUnits ρ x) ∧
      ∀ g, act g (onUnits ρL y) = inc (onUnits ρ (χ (e g))) * onUnits ρL y := by
  have hcomm (a : Kˣ) : onUnits ρL (inc a) = inc (onUnits ρ a) :=
    Units.ext (hρL a)
  refine ⟨by rw [← map_pow, hx, hcomm], fun g => ?_⟩
  have h : act g (onUnits ρL y) = onUnits ρL (act (e g) y) :=
    Units.ext (he g y).symm
  rw [h, hy, map_mul, hcomm]

omit [FiniteDimensional K L] [IsGalois K L] in
private lemma inv_eigen {y : Lˣ} (χ : (L ≃ₐ[K] L) →* Kˣ)
    (hy : ∀ g, act g y = inc (χ g) * y) (g : L ≃ₐ[K] L) :
    act g y⁻¹ = inc ((χ g)⁻¹) * y⁻¹ := by
  rw [map_inv, hy, map_inv, mul_inv_rev, mul_comm]

private lemma multiplier {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {x : Kˣ} {y : Lˣ} (hx : y ^ 3 = inc x) :
    ∃ χ : (L ≃ₐ[K] L) →* Kˣ, ∀ g, act g y = inc (χ g) * y := by
  classical
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) 3 :=
    hζ.map_of_injective (algebraMap K L).injective
  have hr (g : L ≃ₐ[K] L) : (act g y / y) ^ 3 = 1 := by
    rw [div_pow, ← map_pow, hx, act_inc, div_self']
  have hroot (g : L ≃ₐ[K] L) : ∃ t : Kˣ, inc t = act g y / y := by
    obtain ⟨j, _, hj⟩ := hζL.eq_pow_of_pow_eq_one (congrArg Units.val (hr g))
    have hζ0 : ζ ≠ 0 := by
      intro h
      simpa [h] using hζ.pow_eq_one
    refine ⟨(Units.mk0 ζ hζ0) ^ j, Units.ext ?_⟩
    change algebraMap K L (ζ ^ j) = (act g y / y : Lˣ).val
    rw [map_pow, hj]
  choose t ht using hroot
  have he (g : L ≃ₐ[K] L) : act g y = inc (t g) * y := by
    rw [ht, div_mul_cancel]
  refine ⟨{ toFun := t, map_one' := ?_, map_mul' := ?_ }, he⟩
  · apply inc_injective (L := L)
    rw [ht, map_one]
    exact div_self' y
  · intro g h
    apply inc_injective (L := L)
    apply mul_right_cancel (b := y)
    calc
      inc (t (g * h)) * y = act (g * h) y := (he _).symm
      _ = act g (act h y) := rfl
      _ = inc (t g * t h) * y := by
        rw [he h, map_mul, act_inc, he g, map_mul]
        ac_rfl


private theorem bound : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1.H1
  classical
  intro K _ ζ hζ σ τ _ _ _ hσζ hτζ L _ _ _ _ hcomm hpow σL τL hσL hτL hτ flip hσ
  let G := L ≃ₐ[K] L
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  let : HasEnoughRootsOfUnity K 3 := ⟨⟨ζ, hζ⟩, inferInstance⟩
  let : HasEnoughRootsOfUnity K (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd K (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)
  have hχpow (χ : G →* Kˣ) (g : G) : χ g ^ 3 = 1 := by
    rw [← map_pow, hpow, map_one]
  have witnesses (χ : G →* Kˣ) :
      ∃ (x : Kˣ) (y : Lˣ), y ^ 3 = inc x ∧
        (∀ g : G, act g y = inc (χ g) * y) := by
    obtain ⟨y, hy⟩ := eigenunit χ
    obtain ⟨x, hx⟩ := descend (y ^ 3) (fun g => by
      rw [map_pow, hy, mul_pow, ← map_pow, hχpow, map_one, one_mul])
    exact ⟨x, y, hx.symm, hy⟩
  choose x y hx hy using witnesses
  let C : Subgroup Kˣ := Cubes K
  have hτclass (χ : G →* Kˣ) : (onUnits τ (x χ) : Kˣ ⧸ C) = (x χ : Kˣ ⧸ C)⁻¹ := by
    obtain ⟨hc, he⟩ := transport (hx χ) χ (hy χ) τ τL hτL (fun g => g⁻¹)
      (fun g z => by simpa using hτ g⁻¹ z)
    have he' (g : G) : act g (onUnits τL (y χ)) =
        inc ((χ g)⁻¹) * onUnits τL (y χ) := by
      have h := he g
      rw [root_action hζ τ _ (hχpow χ g⁻¹) false hτζ] at h
      simpa only [Bool.false_eq_true, ↓reduceIte, map_inv] using h
    rw [← QuotientGroup.mk_inv]
    exact same_class hc (by rw [inv_pow, hx, map_inv]) _ he' (inv_eigen χ (hy χ))
  have hσclass (χ : G →* Kˣ) :
      if flip then (onUnits σ (x χ) : Kˣ ⧸ C) = x χ
      else (onUnits σ (x χ) : Kˣ ⧸ C) = (x χ : Kˣ ⧸ C)⁻¹ := by
    cases flip
    · simp only [Bool.false_eq_true, ↓reduceIte] at hσ ⊢
      obtain ⟨hc, he⟩ := transport (hx χ) χ (hy χ) σ σL hσL id hσ
      have he' (g : G) : act g (onUnits σL (y χ)) =
          inc ((χ g)⁻¹) * onUnits σL (y χ) := by
        simpa only [id_eq, root_action hζ σ _ (hχpow χ g) true hσζ,
          ↓reduceIte] using he g
      rw [← QuotientGroup.mk_inv]
      exact same_class hc (by rw [inv_pow, hx, map_inv]) _ he' (inv_eigen χ (hy χ))
    · simp only [↓reduceIte] at hσ ⊢
      obtain ⟨hc, he⟩ := transport (hx χ) χ (hy χ) σ σL hσL (fun g => g⁻¹)
        (fun g z => by simpa using hσ g⁻¹ z)
      have he' (g : G) : act g (onUnits σL (y χ)) =
          inc (χ g) * onUnits σL (y χ) := by
        have h := he g
        rw [root_action hζ σ _ (hχpow χ g⁻¹) true hσζ] at h
        simpa only [↓reduceIte, map_inv, inv_inv] using h
      exact same_class hc (hx χ) _ he' (hy χ)
  let f (χ : G →* Kˣ) : { u : Kˣ ⧸ C //
      ∃ a : Kˣ, (a : Kˣ ⧸ C) = u ∧
        (∃ b : Lˣ, b ^ 3 = inc a) ∧
        (if flip then (onUnits σ a : Kˣ ⧸ C) = u
         else (onUnits σ a : Kˣ ⧸ C) = u⁻¹) ∧
        (onUnits τ a : Kˣ ⧸ C) = u⁻¹ } :=
    ⟨x χ, x χ, rfl, ⟨y χ, hx χ⟩, hσclass χ, hτclass χ⟩
  have hf : Function.Injective f := fun χ ψ h =>
    same_character hζ (hx χ) (hx ψ) χ ψ (hy χ) (hy ψ) (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    rintro ⟨u, a, rfl, ⟨b, hb⟩, _, _⟩
    obtain ⟨χ, hχ⟩ := multiplier hζ hb
    exact ⟨χ, Subtype.ext (same_class (hx χ) hb χ (hy χ) hχ)⟩
  exact le_of_eq ((CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G K).symm.trans
    (Nat.card_congr (Equiv.ofBijective f ⟨hf, hs⟩)))

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1.H1 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H1.bound
