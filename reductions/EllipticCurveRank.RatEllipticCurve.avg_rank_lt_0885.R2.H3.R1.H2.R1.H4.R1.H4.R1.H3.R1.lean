import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H2.R1.H4.R1.H4.R1.H3.

Target: for a quadratic field F = Q(sqrt m), m squarefree, m != 1, m != -3, the group
V(F) of classes x mod cubes with (x) = I^3 is finite and
|V(F)| <= 3 |Cl(F)[3]| (m > 0) or |V(F)| <= |Cl(F)[3]| (m < 0).

Proved in this file: the exact sequence 1 -> units mod cubes -> V(F) -> Cl(F)[3], by fiber counting over the
ideal class map (principal ideal lemmas adapted from the merged weakBSD Selmer proof, which
adapts Michael Stoll's EllipticCurves, Apache-2.0), and the bound on the image of the units
from the Dirichlet unit theorem in Mathlib.

Open hypotheses:
1. H1: every torsion unit of F is a cube of a unit (true since 3 does not divide the number
   of roots of unity when m != -3).
2. H2: the unit rank of F is at most 1, and 0 when m < 0 (Dirichlet: real quadratic fields
   have rank 1, imaginary quadratic fields have rank 0).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal
open scoped nonZeroDivisors Classical

section Kit

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

section PrincipalIdeal

variable [IsDomain R]

lemma kspanSingleton_eq_one_iff {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]

/-- `toPrincipalIdeal x = 1` exactly when `x` is a unit of `R`: the kernel of the principal-ideal
map is the image of `Rˣ`. -/
lemma ktoPrincipalIdeal_eq_one_iff (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, kspanSingleton_eq_one_iff u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩

/-- `ClassGroup.mk I = 1` exactly when the unit fractional ideal `I` is principal, with the
generator provided as a unit of `K`. Variant of `ClassGroup.mk_eq_one_iff` avoiding
`Submodule.IsPrincipal`. -/
lemma kmk_eq_one_iff_exists {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h ↦ Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩

end PrincipalIdeal

end Kit

open NumberField

/-- H1: torsion units of the quadratic field are cubes of units. -/
def H1 : Prop :=
  ∀ (m : ℤ), Squarefree m → m ≠ 1 → m ≠ -3 →
    ∀ (hm : Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))),
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := ⟨hm⟩
    ∀ ζ ∈ NumberField.Units.torsion (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))),
      ∃ w : (NumberField.RingOfIntegers
        (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))ˣ, w ^ 3 = ζ

/-- H2: the unit rank of the quadratic field is at most 1, and 0 if m < 0. -/
def H2 : Prop :=
  ∀ (m : ℤ), Squarefree m → m ≠ 1 → m ≠ -3 →
    ∀ (hm : Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))),
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := ⟨hm⟩
    NumberField.Units.rank (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) ≤
      (if 0 < m then 1 else 0)

lemma cube_quot {F : Type} [Field F] (s : Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range) :
    s ^ 3 = 1 := by
  induction s using QuotientGroup.induction_on with
  | H a =>
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩

lemma unit_bound (F : Type) [Field F] [NumberField F]
    (htors : ∀ ζ ∈ NumberField.Units.torsion F, ∃ w : (𝓞 F)ˣ, w ^ 3 = ζ)
    (hr : NumberField.Units.rank F ≤ 1) :
    Finite { u : Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range // ∃ a : (𝓞 F)ˣ,
        (QuotientGroup.mk (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) a) :
          Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range) = u } ∧
    Nat.card { u : Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range // ∃ a : (𝓞 F)ˣ,
        (QuotientGroup.mk (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) a) :
          Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range) = u } ≤ 3 ^ NumberField.Units.rank F := by
  let ι : (𝓞 F)ˣ →* Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range :=
    (QuotientGroup.mk' _).comp (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F))
  suffices h : Finite ι.range ∧ Nat.card ι.range ≤ 3 ^ NumberField.Units.rank F by
    exact h
  have hζ : ∀ ζ : NumberField.Units.torsion F, ι (ζ : (𝓞 F)ˣ) = 1 := by
    intro ζ
    obtain ⟨w, hw⟩ := htors ζ ζ.2
    rw [← hw, map_pow]
    exact cube_quot _
  rcases Nat.lt_or_ge (NumberField.Units.rank F) 1 with h0 | h1
  · have hr0 : NumberField.Units.rank F = 0 := by omega
    haveI : IsEmpty (Fin (NumberField.Units.rank F)) := by rw [hr0]; infer_instance
    have hbot : ι.range = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      obtain ⟨⟨ζ, e⟩, hx, -⟩ := NumberField.Units.exist_unique_eq_mul_prod F x
      rw [Subgroup.mem_bot, hx, map_mul, hζ, Finset.univ_eq_empty, Finset.prod_empty,
        map_one]
      exact one_mul (M := Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range) _
    rw [hbot, hr0]
    refine ⟨inferInstance, ?_⟩
    rw [Subgroup.card_bot]
    simp
  · have hr1 : NumberField.Units.rank F = 1 := by omega
    let i0 : Fin (NumberField.Units.rank F) := ⟨0, by omega⟩
    haveI : Subsingleton (Fin (NumberField.Units.rank F)) := ⟨fun a b => Fin.ext (by omega)⟩
    let g := ι (NumberField.Units.fundSystem F i0)
    have hle : ι.range ≤ Subgroup.zpowers g := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨⟨ζ, e⟩, hx, -⟩ := NumberField.Units.exist_unique_eq_mul_prod F x
      have hxg : ι x = g ^ (e i0) := by
        rw [hx, map_mul, hζ, Fintype.prod_subsingleton _ i0, map_zpow]
        exact one_mul (M := Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range) _
      rw [hxg]
      exact zpow_mem (Subgroup.mem_zpowers g) _
    have hg3 : g ^ 3 = 1 := cube_quot g
    have hord : 0 < orderOf g :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hg3⟩)
    have hcardz : Nat.card (Subgroup.zpowers g) = orderOf g := Nat.card_zpowers g
    haveI : Finite (Subgroup.zpowers g) := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle), ?_⟩
    rw [hr1, pow_one]
    calc Nat.card ι.range ≤ Nat.card (Subgroup.zpowers g) :=
          Subgroup.card_le_of_le hle
      _ = orderOf g := hcardz
      _ ≤ 3 := orderOf_le_of_pow_eq_one (by norm_num) hg3

lemma unit_pow_eq {F : Type} [Field F] [NumberField F] (x : Fˣ)
    (I : FractionalIdeal (𝓞 F)⁰ F) (hI : I ^ 3 = FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F)) :
    ∃ hI0 : I ≠ 0, (Units.mk0 I hI0) ^ 3 = toPrincipalIdeal (𝓞 F) F x := by
  have hI0 : I ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num), eq_comm, FractionalIdeal.spanSingleton_eq_zero_iff] at hI
    exact x.ne_zero hI
  refine ⟨hI0, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, coe_toPrincipalIdeal, hI]

lemma fiber_step {F : Type} [Field F] [NumberField F] (x1 x2 : Fˣ)
    (I1 I2 : FractionalIdeal (𝓞 F)⁰ F)
    (hI1 : I1 ^ 3 = FractionalIdeal.spanSingleton (𝓞 F)⁰ (x1 : F))
    (hI2 : I2 ^ 3 = FractionalIdeal.spanSingleton (𝓞 F)⁰ (x2 : F))
    (h01 : I1 ≠ 0) (h02 : I2 ≠ 0)
    (heq : ClassGroup.mk F (Units.mk0 I1 h01) = ClassGroup.mk F (Units.mk0 I2 h02)) :
    ∃ a : (𝓞 F)ˣ,
      (QuotientGroup.mk x1 : Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range) =
        QuotientGroup.mk (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) a) * QuotientGroup.mk x2 := by
  obtain ⟨h01', hJ1⟩ := unit_pow_eq x1 I1 hI1
  obtain ⟨h02', hJ2⟩ := unit_pow_eq x2 I2 hI2
  have h1 : ClassGroup.mk F (Units.mk0 I1 h01 * (Units.mk0 I2 h02)⁻¹) = 1 := by
    rw [map_mul, map_inv, heq, mul_inv_cancel]
  obtain ⟨z, hz⟩ := (kmk_eq_one_iff_exists (R := 𝓞 F) (K := F)).mp h1
  have hz3 : toPrincipalIdeal (𝓞 F) F (x1 * x2⁻¹ * (z ^ 3)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, map_pow, hz, ← hJ1, ← hJ2, mul_pow, inv_pow]
    exact mul_inv_cancel _
  obtain ⟨a, ha⟩ := (ktoPrincipalIdeal_eq_one_iff _).mp hz3
  refine ⟨a, ?_⟩
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
  refine ⟨z⁻¹, ?_⟩
  rw [ha, mul_right_comm _ ((z ^ 3)⁻¹) x2, inv_mul_cancel_right, inv_mul_cancel_left,
    powMonoidHom_apply, inv_pow]

theorem key (F : Type) [Field F] [NumberField F] (B : ℕ)
    (hU : Finite { u : Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range // ∃ a : (𝓞 F)ˣ,
        (QuotientGroup.mk (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) a) :
          Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range) = u } ∧
      Nat.card { u : Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range // ∃ a : (𝓞 F)ˣ,
        (QuotientGroup.mk (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) a) :
          Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range) = u } ≤ B) :
    Finite { u : Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range //
      ∃ x : Fˣ, (x : Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range) = u ∧
        ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F,
          I ^ 3 = FractionalIdeal.spanSingleton
            (nonZeroDivisors (NumberField.RingOfIntegers F)) (x : F) } ∧
    Nat.card { u : Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range //
      ∃ x : Fˣ, (x : Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range) = u ∧
        ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F,
          I ^ 3 = FractionalIdeal.spanSingleton
            (nonZeroDivisors (NumberField.RingOfIntegers F)) (x : F) } ≤
      B * Nat.card { c : ClassGroup (NumberField.RingOfIntegers F) // c ^ 3 = 1 } := by
  obtain ⟨hUfin, hUcard⟩ := hU
  set C := (powMonoidHom 3 : Fˣ →* Fˣ).range with hC
  set V := { u : Fˣ ⧸ C // ∃ x : Fˣ, (x : Fˣ ⧸ C) = u ∧
        ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F,
          I ^ 3 = FractionalIdeal.spanSingleton
            (nonZeroDivisors (NumberField.RingOfIntegers F)) (x : F) } with hV
  set W := { u : Fˣ ⧸ C // ∃ a : (𝓞 F)ˣ,
        (QuotientGroup.mk (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) a) : Fˣ ⧸ C) = u } with hW
  set Cl3 := { c : ClassGroup (NumberField.RingOfIntegers F) // c ^ 3 = 1 } with hCl3
  have hI0 : ∀ v : V, v.2.choose_spec.2.choose ≠ 0 := fun v =>
    (unit_pow_eq _ _ v.2.choose_spec.2.choose_spec).1
  let Φ : V → ClassGroup (𝓞 F) := fun v => ClassGroup.mk F (Units.mk0 _ (hI0 v))
  have hΦ3 : ∀ v : V, Φ v ^ 3 = 1 := by
    intro v
    obtain ⟨_, hJ⟩ := unit_pow_eq _ _ v.2.choose_spec.2.choose_spec
    change (ClassGroup.mk F (Units.mk0 _ (hI0 v))) ^ 3 = 1
    rw [← map_pow, hJ]
    exact (kmk_eq_one_iff_exists (R := 𝓞 F) (K := F)).mpr ⟨_, rfl⟩
  have hne : Nonempty V := ⟨⟨1, 1, rfl, 1, by simp⟩⟩
  let r : V → V := fun v => Function.invFun Φ (Φ v)
  have hr : ∀ v : V, Φ (r v) = Φ v := fun v => Function.invFun_eq ⟨v, rfl⟩
  have hfib : ∀ v : V, ∃ a : (𝓞 F)ˣ,
      (QuotientGroup.mk (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) a) : Fˣ ⧸ C) =
        v.1 * (r v).1⁻¹ := by
    intro v
    obtain ⟨a, ha⟩ := fiber_step _ _ _ _ v.2.choose_spec.2.choose_spec
      (r v).2.choose_spec.2.choose_spec (hI0 v) (hI0 (r v)) (hr v).symm
    refine ⟨a, ?_⟩
    rw [← v.2.choose_spec.1, ← (r v).2.choose_spec.1, ha, mul_inv_cancel_right]
  let τ : V → Cl3 × W := fun v => (⟨Φ v, hΦ3 v⟩, ⟨v.1 * (r v).1⁻¹, hfib v⟩)
  have hτ : Function.Injective τ := by
    intro v w hvw
    have h1 : Φ v = Φ w := congrArg (fun p => p.1.1) hvw
    have h2 : v.1 * (r v).1⁻¹ = w.1 * (r w).1⁻¹ := congrArg (fun p => p.2.1) hvw
    have hrr : r v = r w := by
      change Function.invFun Φ (Φ v) = Function.invFun Φ (Φ w)
      rw [h1]
    rw [hrr] at h2
    have h3 := congrArg (fun t => t * ((r w).1 : Fˣ ⧸ C)) h2
    simp only [inv_mul_cancel_right] at h3
    exact Subtype.ext h3
  haveI : Finite Cl3 := inferInstance
  haveI : Finite W := hUfin
  refine ⟨Finite.of_injective τ hτ, ?_⟩
  calc Nat.card V ≤ Nat.card (Cl3 × W) := Nat.card_le_card_of_injective τ hτ
    _ = Nat.card Cl3 * Nat.card W := Nat.card_prod _ _
    _ ≤ Nat.card Cl3 * B := Nat.mul_le_mul_left _ hUcard
    _ = B * Nat.card Cl3 := mul_comm _ _

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro htor hrk m hsq h1 h3 hm
  letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := ⟨hm⟩
  have hr := hrk m hsq h1 h3 hm
  have ht := htor m hsq h1 h3 hm
  have hr1 : NumberField.Units.rank
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) ≤ 1 := by
    split_ifs at hr <;> omega
  obtain ⟨hfin, hcard⟩ := unit_bound _ ht hr1
  refine key (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))
    (if 0 < m then 3 else 1) ⟨hfin, hcard.trans ?_⟩
  split_ifs at hr ⊢ with hpos
  · calc 3 ^ NumberField.Units.rank (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))
          ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) hr
      _ = 3 := by norm_num
  · rw [show NumberField.Units.rank
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 0 by omega, pow_zero]

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
