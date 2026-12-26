import OMAStatements.S_mo_446698
import Mathlib

open OMA.S_mo_446698

private lemma origin_dual_equiv (k : Type*) [Field k] :
    (∃ e1 : Module.Dual (MvPolynomial (Fin 2) k) (originIdeal k) ≃ₗ[MvPolynomial (Fin 2) k]
      MvPolynomial (Fin 2) k, ∀ r a, e1.symm r a = r * a.1) ∧
    (∀ (φ : Module.Dual (MvPolynomial (Fin 2) k) (originIdeal k)),
      ∃ r : MvPolynomial (Fin 2) k, ∀ a : originIdeal k, φ a = r * a.1) := by
  set R := MvPolynomial (Fin 2) k
  set X0 : R := MvPolynomial.X 0
  set X1 : R := MvPolynomial.X 1
  have hX0_mem : X0 ∈ originIdeal k := Ideal.subset_span (Or.inl rfl)
  have hX1_mem : X1 ∈ originIdeal k := Ideal.subset_span (Or.inr rfl)
  have hdiv : ∀ (p q : R), X1 * p = X0 * q → ∃ r : R, p = r * X0 ∧ q = r * X1 := by
    intro p q hpq
    -- Evaluating at X0 = 0 gives X1 * p(0, y) = 0, so p(0, y) = 0, hence X0 ∣ p!
    let ev0 : R →+* Polynomial k :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then 0 else Polynomial.X)
    have hmul0 : Polynomial.X * ev0 p = 0 := by
      have hevX0 : ev0 X0 = 0 := by
        change MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
          (MvPolynomial.X 0) = 0
        rw [MvPolynomial.eval₂_X]; simp
      have hevX1 : ev0 X1 = Polynomial.X := by
        change MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
          (MvPolynomial.X 1) = Polynomial.X
        rw [MvPolynomial.eval₂_X]; simp
      have h := congrArg ev0 hpq
      rw [map_mul, map_mul, hevX1, hevX0, zero_mul] at h
      exact h
    have hp0 : ev0 p = 0 := (mul_eq_zero.mp hmul0).resolve_left Polynomial.X_ne_zero
    have hsupp_pos : ∀ d ∈ p.support, 1 ≤ d 0 := by
      intro d hd
      by_contra h0
      have hd0 : d 0 = 0 := by omega
      have hcd : (ev0 p).coeff (d 1) = MvPolynomial.coeff d p := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
        · dsimp only [ev0]
          rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
          simp [hd0]
        · intro e _ hne
          dsimp only [ev0]
          rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
          by_cases he0 : e 0 = 0
          · simp only [Fin.isValue, ↓reduceIte, he0, pow_zero, one_mul,
              one_ne_zero, Polynomial.coeff_C_mul_X_pow]
            have hne1 : e 1 ≠ d 1 := by
              intro h1; apply hne; apply Finsupp.ext; intro i
              fin_cases i <;> simp [he0, hd0, h1]
            simp [hne1.symm]
          · simp [zero_pow he0]
        · intro hnot; exact absurd hd hnot
      rw [hp0, Polynomial.coeff_zero] at hcd
      exact MvPolynomial.mem_support_iff.mp hd hcd.symm
    let r : R := ∑ d ∈ p.support,
      MvPolynomial.monomial (d - Finsupp.single (0 : Fin 2) 1) (MvPolynomial.coeff d p)
    have hpr : p = r * X0 := by
      dsimp only [r]
      rw [Finset.sum_mul]
      conv_lhs => rw [p.as_sum]
      apply Finset.sum_congr rfl; intro d hd
      have hd0 : 1 ≤ d 0 := hsupp_pos d hd
      change MvPolynomial.monomial d (MvPolynomial.coeff d p) =
        MvPolynomial.monomial (d - Finsupp.single (0 : Fin 2) 1) (MvPolynomial.coeff d p) *
          MvPolynomial.X 0
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      congr 1; congr 1; apply Finsupp.ext; intro i; fin_cases i <;> simp <;> omega
    have hqr : q = r * X1 := by
      have hcancel : X0 * q = X0 * (r * X1) := by
        rw [← hpq, hpr]; ring
      have hX0_ne : X0 ≠ 0 := MvPolynomial.X_ne_zero 0
      exact mul_left_cancel₀ hX0_ne hcancel
    exact ⟨r, hpr, hqr⟩
  have hrep : ∀ (φ : Module.Dual R (originIdeal k)),
      ∃ r : R, ∀ a : originIdeal k, φ a = r * a.1 := by
    intro φ
    have hrel : X1 * φ ⟨X0, hX0_mem⟩ = X0 * φ ⟨X1, hX1_mem⟩ := by
      have h1 : X1 • (⟨X0, hX0_mem⟩ : originIdeal k) = X0 • (⟨X1, hX1_mem⟩ : originIdeal k) := by
        apply Subtype.ext; change X1 * X0 = X0 * X1; ring
      have h := congrArg φ h1
      rw [map_smul, map_smul] at h
      exact h
    obtain ⟨r, hr0, hr1⟩ := hdiv _ _ hrel
    refine ⟨r, ?_⟩
    intro ⟨a, ha⟩
    have hgen : ∀ (b : R) (hb : b ∈ originIdeal k), φ ⟨b, hb⟩ = r * b := by
      intro b hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ (rfl | rfl)
        · rw [hr0, mul_comm]
        · rw [hr1, mul_comm]
      · change φ 0 = r * 0; simp
      · intro u v hu hv ihu ihv
        have := map_add φ ⟨u, hu⟩ ⟨v, hv⟩
        change φ ⟨u + v, _⟩ = r * (u + v)
        rw [show (⟨u + v, _⟩ : originIdeal k) = ⟨u, hu⟩ + ⟨v, hv⟩ from rfl,
          map_add, ihu, ihv, mul_add]
      · intro s u hu ihu
        have := map_smul φ s ⟨u, hu⟩
        change φ ⟨s * u, _⟩ = r * (s * u)
        rw [show (⟨s * u, _⟩ : originIdeal k) = s • ⟨u, hu⟩ from rfl,
          map_smul, smul_eq_mul, ihu]; ring
    exact hgen a ha
  let toDual : R →ₗ[R] Module.Dual R (originIdeal k) :=
    { toFun := fun r =>
        { toFun := fun a => r * a.1
          map_add' := fun a b => mul_add r a.1 b.1
          map_smul' := fun s a => by simp [smul_eq_mul]; ring }
      map_add' := fun r s => LinearMap.ext fun a => add_mul r s a.1
      map_smul' := fun s r => LinearMap.ext fun a => by simp [smul_eq_mul]; ring }
  have hbij : Function.Bijective toDual := by
    refine ⟨?_, ?_⟩
    · intro r s hrs
      have h := LinearMap.congr_fun hrs ⟨X0, hX0_mem⟩
      change r * X0 = s * X0 at h
      exact mul_right_cancel₀ (MvPolynomial.X_ne_zero 0) h
    · intro φ
      obtain ⟨r, hr⟩ := hrep φ
      exact ⟨r, LinearMap.ext fun a => (hr a).symm⟩
  exact ⟨⟨(LinearEquiv.ofBijective toDual hbij).symm, fun r a => rfl⟩, hrep⟩

theorem OMA.solution : type_of% @OMA.S_mo_446698.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ M N _ _ _ _ f
    refine ⟨?_, fun ω hne h0 => hne (by rw [h0, map_zero]),
      fun ω hne h0 => hne ?_⟩
    · apply LinearMap.ext; intro x
      apply LinearMap.ext; intro φ
      rfl
    · have hnat : mapDD f (evalDD R M ω) = evalDD R N (f ω) := rfl
      rw [← hnat, h0, map_zero]
  · intro R _ M _ _
    apply LinearMap.ext; intro φ
    apply LinearMap.ext; intro x
    rfl
  · intro R _ n
    refine ⟨?_, ?_⟩
    · intro u v huv
      funext i
      have h := LinearMap.congr_fun huv (LinearMap.proj i)
      exact h
    · intro ψ
      refine ⟨fun i => ψ (LinearMap.proj i), ?_⟩
      apply LinearMap.ext; intro φ
      have hφ : φ = ∑ i : Fin n, φ (Pi.single i 1) • LinearMap.proj i := by
        apply LinearMap.ext; intro v
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        conv_lhs => rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : R) by
          funext j; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
      calc (evalDD R (Fin n → R) (fun i => ψ (LinearMap.proj i))) φ
          = φ (fun i => ψ (LinearMap.proj i)) := rfl
        _ = ∑ i : Fin n, φ (Pi.single i 1) * ψ (LinearMap.proj i) := by
            conv_lhs => rw [hφ]
            simp [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        _ = ψ (∑ i : Fin n, φ (Pi.single i 1) • LinearMap.proj i) := by
            rw [map_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [map_smul, smul_eq_mul]
        _ = ψ φ := by rw [← hφ]
  · intro k _
    set R := MvPolynomial (Fin 2) k
    obtain ⟨⟨e1, he1⟩, hrep⟩ := origin_dual_equiv k
    let eR : Module.Dual R R ≃ₗ[R] R :=
      { toFun := fun f => f 1
        invFun := fun r => LinearMap.mulLeft R r
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => LinearMap.ext fun r => by
          have := map_smul f r 1; simpa [smul_eq_mul, mul_comm] using this.symm
        right_inv := fun r => mul_one r }
    let e2 : Module.Dual R (Module.Dual R (originIdeal k)) ≃ₗ[R] R :=
      (LinearEquiv.congrLeft R R e1).trans eR
    have hinj : Function.Injective (evalDD R (originIdeal k)) := by
      intro a b hab
      apply Subtype.ext
      let inc : Module.Dual R (originIdeal k) := (originIdeal k).subtype
      have h := LinearMap.congr_fun hab inc
      exact h
    have hnot_surj : ¬ Function.Surjective (evalDD R (originIdeal k)) := by
      intro hsurj
      -- Define ψ ∈ (originIdeal k)** corresponding to 1 ∈ R: ψ(φ) = r where φ(x) = r * x!
      let ψ : Module.Dual R (Module.Dual R (originIdeal k)) := e2.symm 1
      obtain ⟨a, ha⟩ := hsurj ψ
      -- Applying e2 to both sides yields a.1 = 1, contradicting 1 ∉ (X0, X1)!
      have ha1 : a.1 = 1 := by
        have hcomp : ∀ x : originIdeal k, e2 (evalDD R (originIdeal k) x) = x.1 := by
          intro x
          change (e1.symm 1) x = x.1
          rw [he1 1 x, one_mul]
        have := congrArg e2 ha
        rw [hcomp a] at this
        simpa [ψ] using this
      have hmem1 : (1 : R) ∈ originIdeal k := by rw [← ha1]; exact a.2
      let ev0 : R →+* k := MvPolynomial.eval (fun _ : Fin 2 => (0 : k))
      have hle : originIdeal k ≤ RingHom.ker ev0 := by
        refine Ideal.span_le.mpr ?_
        rintro _ (rfl | rfl)
        · exact MvPolynomial.eval_X 0
        · exact MvPolynomial.eval_X 1
      have h0 : ev0 1 = 0 := hle hmem1
      rw [map_one] at h0
      exact one_ne_zero h0
    exact ⟨⟨e1⟩, ⟨e2⟩, hinj, hnot_surj⟩
