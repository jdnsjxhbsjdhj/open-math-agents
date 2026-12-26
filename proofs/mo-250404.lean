import OMAStatements.S_mo_250404
import Mathlib

open OMA.S_mo_250404

theorem OMA.solution : type_of% @OMA.S_mo_250404.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I
    dsimp only
    set π : (R ⧸ I ^ 2) →ₗ[R] (R ⧸ I) := Submodule.factor (Ideal.pow_le_self two_ne_zero)
    have hsurj : Function.Surjective π := by
      intro q
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨Submodule.Quotient.mk r, rfl⟩
    have hsq : ∀ x y : R ⧸ I ^ 2, x ∈ LinearMap.ker π → y ∈ LinearMap.ker π → x * y = 0 := by
      intro x y hx hy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [LinearMap.mem_ker] at hx hy
      have ha : a ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hx
      have hb : b ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hy
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_two]; exact Ideal.mul_mem_mul ha hb)
    have hann : ∀ a ∈ I,
        ∀ m : (I : Submodule R R) ⧸ (I ^ 2 : Submodule R R).comap (I : Submodule R R).subtype,
        a • m = 0 := by
      intro a ha m
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      change Submodule.Quotient.mk (a • (⟨x, hx⟩ : (I : Submodule R R))) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change a * x ∈ I ^ 2
      rw [pow_two]; exact Ideal.mul_mem_mul ha hx
    let toKer : (I : Submodule R R) →ₗ[R] LinearMap.ker π :=
      (Submodule.mkQ (I ^ 2 : Submodule R R)).comp (I : Submodule R R).subtype |>.codRestrict
        (LinearMap.ker π) (fun ⟨x, hx⟩ => by
          rw [LinearMap.mem_ker]
          change Ideal.Quotient.mk I x = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    have hker_toKer : (I ^ 2 : Submodule R R).comap (I : Submodule R R).subtype ≤
        LinearMap.ker toKer := by
      intro ⟨x, hx⟩ hmem
      rw [LinearMap.mem_ker]; apply Subtype.ext
      change Ideal.Quotient.mk (I ^ 2) x = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    let φ : ((I : Submodule R R) ⧸ (I ^ 2 : Submodule R R).comap (I : Submodule R R).subtype) →ₗ[R]
        LinearMap.ker π := Submodule.liftQ _ toKer hker_toKer
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro u v huv
        obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        apply (Submodule.Quotient.eq _).mpr
        have heq : Ideal.Quotient.mk (I ^ 2) a = Ideal.Quotient.mk (I ^ 2) b :=
          congrArg Subtype.val huv
        change a - b ∈ I ^ 2
        exact Ideal.Quotient.eq.mp heq
      · rintro ⟨q, hq⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [LinearMap.mem_ker] at hq
        have hr : r ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hq
        exact ⟨Submodule.Quotient.mk ⟨r, hr⟩, Subtype.ext rfl⟩
    exact ⟨hsurj, hsq, hann, ⟨LinearEquiv.ofBijective φ hbij⟩⟩
  · intro k _ m
    dsimp only
    set R := Polynomial k
    set f : R := Polynomial.X ^ m
    set I : Ideal R := Ideal.span {f}
    have hpow : I ^ 2 = Ideal.span {f ^ 2} := by
      rw [pow_two, Ideal.span_singleton_mul_span_singleton, ← pow_two]
    have hmemI : ∀ p : R, p ∈ I ↔ f ∣ p := fun p => Ideal.mem_span_singleton
    have hmemI2 : ∀ p : R, p ∈ I ^ 2 ↔ f ^ 2 ∣ p := by
      intro p; rw [hpow]; exact Ideal.mem_span_singleton
    let gen : (I : Submodule R R) := ⟨f, Ideal.subset_span rfl⟩
    let mkMap : R →ₗ[R] ((I : Submodule R R) ⧸ (I ^ 2 : Submodule R R).comap (I : Submodule R R).subtype) :=
      (Submodule.mkQ _).comp (LinearMap.toSpanSingleton R (I : Submodule R R) gen)
    have hker : I ≤ LinearMap.ker mkMap := by
      intro p hp
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (p • gen) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change p * f ∈ I ^ 2
      obtain ⟨q, rfl⟩ := (hmemI p).mp hp
      rw [hmemI2]
      exact ⟨q, by ring⟩
    let ψ : (R ⧸ I) →ₗ[R]
        ((I : Submodule R R) ⧸ (I ^ 2 : Submodule R R).comap (I : Submodule R R).subtype) :=
      Submodule.liftQ I mkMap hker
    have hbij : Function.Bijective ψ := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        apply (Submodule.Quotient.eq _).mpr
        have hdiff : ψ (Submodule.Quotient.mk (a - b)) = 0 := by
          change ψ (Submodule.Quotient.mk a - Submodule.Quotient.mk b) = 0
          rw [map_sub, hxy, sub_self]
        change Submodule.Quotient.mk ((a - b) • gen) = 0 at hdiff
        rw [Submodule.Quotient.mk_eq_zero] at hdiff
        change (a - b) * f ∈ I ^ 2 at hdiff
        rw [hmemI2] at hdiff
        obtain ⟨q, hq⟩ := hdiff
        have hmul : (a - b) * f = (q * f) * f := by rw [hq]; ring
        have hab : a - b = q * f := by
          ext d
          have hc := congrArg (fun p : Polynomial k => p.coeff (d + m)) hmul
          rw [show (a - b) * f = (a - b) * Polynomial.X ^ m from rfl,
              show q * f * f = (q * f) * Polynomial.X ^ m from rfl,
              Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_X_pow] at hc
          exact hc
        exact (hmemI (a - b)).mpr ⟨q, by rw [hab, mul_comm]⟩
      · intro z
        obtain ⟨⟨p, hp⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        obtain ⟨q, rfl⟩ := (hmemI p).mp hp
        refine ⟨Submodule.Quotient.mk q, ?_⟩
        change Submodule.Quotient.mk (q • gen) = Submodule.Quotient.mk ⟨f * q, hp⟩
        congr 1; apply Subtype.ext; change q * f = f * q; ring
    exact ⟨(LinearEquiv.ofBijective ψ hbij).symm⟩
