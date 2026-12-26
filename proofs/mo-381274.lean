import OMAStatements.S_mo_381274
import Mathlib

namespace OMA_Helpers
open MvPolynomial CategoryTheory

theorem step {A : Type} [CommRing A] {F : Type} [AddCommGroup F] [Module A F] [Module.Projective A F]
    (φ ψ : F →ₗ[A] F) (h1 : LinearMap.ker φ = LinearMap.range ψ) (n : ℕ)
    (h : HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.range φ)) (n + 2)) :
    HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.range ψ)) (n + 1) := by
  let S : ShortComplex (ModuleCat A) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.range ψ).subtype)
      (ModuleCat.ofHom φ.rangeRestrict) (by
        ext ⟨x, hx⟩
        rw [← h1] at hx
        simpa using hx)
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have : x ∈ LinearMap.range ψ := by
        rw [← h1]
        exact congrArg Subtype.val hx
      exact ⟨⟨x, this⟩, rfl⟩
    · rw [ModuleCat.mono_iff_injective]
      exact Subtype.val_injective
    · rw [ModuleCat.epi_iff_surjective]
      exact φ.surjective_rangeRestrict
  have : Projective S.X₂ := (IsProjective.iff_projective (R := A) F).1 inferInstance
  have h2 : HasProjectiveDimensionLT S.X₂ (n + 1) :=
    hasProjectiveDimensionLT_of_ge S.X₂ 1 (n + 1) (by omega)
  exact hS.hasProjectiveDimensionLT_X₁ (n + 1) h2 h

theorem core {A : Type} [CommRing A] {F : Type} [AddCommGroup F] [Module A F] [Module.Projective A F]
    (n : ℕ) : ∀ (φ ψ : F →ₗ[A] F) (_ : LinearMap.ker φ = LinearMap.range ψ)
    (_ : LinearMap.ker ψ = LinearMap.range φ)
    (_ : HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.range φ)) (n + 1)),
    HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.range φ)) 1 ∧
    HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.range ψ)) 1 := by
  induction n with
  | zero =>
    intro φ ψ h1 h2 h
    exact ⟨h, step φ ψ h1 0 (hasProjectiveDimensionLT_of_ge _ 1 2 (by omega))⟩
  | succ n ih =>
    intro φ ψ h1 h2 h
    exact (ih ψ φ h2 h1 (step φ ψ h1 n h)).symm

theorem split {A : Type} [CommRing A] {F : Type} [AddCommGroup F] [Module A F] [Module.Projective A F]
    (φ ψ : F →ₗ[A] F) (h1 : LinearMap.ker φ = LinearMap.range ψ)
    (h2 : LinearMap.ker ψ = LinearMap.range φ) (n : ℕ)
    (h : HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.range φ)) n) :
    ∃ N : F →ₗ[A] F, (∀ x, φ (N x) = φ x) ∧ ∀ x, N (ψ x) = 0 := by
  have h' := (core n φ ψ h1 h2 (hasProjectiveDimensionLT_of_ge _ n (n + 1) (by omega))).1
  have h3 : Projective (ModuleCat.of A (LinearMap.range φ)) :=
    projective_iff_hasProjectiveDimensionLT_one.2 h'
  have h4 : Module.Projective A (LinearMap.range φ) := (IsProjective.iff_projective _).2 h3
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ.rangeRestrict LinearMap.id
    φ.surjective_rangeRestrict
  refine ⟨s ∘ₗ φ.rangeRestrict, fun x => ?_, fun x => ?_⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict x))
  · have : φ.rangeRestrict (ψ x) = 0 := by
      apply Subtype.ext
      have : ψ x ∈ LinearMap.ker φ := h1 ▸ ⟨x, rfl⟩
      exact this
    rw [LinearMap.comp_apply, this, map_zero]

theorem fat (k : Type) [Field k] (r : ℕ) (hr : 2 ≤ r) :
    ∃ I : Ideal (OMA.S_mo_381274.Fat k r), I.FG ∧
        ∀ n : ℕ, ¬ HasProjectiveDimensionLT (ModuleCat.of (OMA.S_mo_381274.Fat k r) I) n := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  let A := OMA.S_mo_381274.Fat k (s + 2)
  let q : Polynomial k := Polynomial.X ^ (s + 2)
  let u : A := AdjoinRoot.mk q Polynomial.X
  have hz : u ^ (s + 2) = 0 := by
    change (AdjoinRoot.mk q Polynomial.X) ^ (s + 2) = 0
    rw [← map_pow]
    exact AdjoinRoot.mk_self
  have key : ∀ (i j : ℕ), i + j = s + 2 → LinearMap.ker (LinearMap.mulLeft A (u ^ i)) =
      LinearMap.range (LinearMap.mulLeft A (u ^ j)) := by
    intro i j hij
    ext a
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.mulLeft_apply]
    constructor
    · intro h
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
      change (AdjoinRoot.mk q Polynomial.X) ^ i * _ = 0 at h
      rw [← map_pow, ← map_mul, AdjoinRoot.mk_eq_zero] at h
      obtain ⟨c, hc⟩ := h
      refine ⟨AdjoinRoot.mk q c, ?_⟩
      change (AdjoinRoot.mk q Polynomial.X) ^ j * _ = _
      rw [← map_pow, ← map_mul]
      congr 1
      apply mul_left_cancel₀ (pow_ne_zero i (Polynomial.X_ne_zero (R := k)))
      rw [hc, ← mul_assoc, ← pow_add, hij]
    · rintro ⟨y, rfl⟩
      rw [← mul_assoc, ← pow_add, hij, hz, zero_mul]
  refine ⟨LinearMap.range (LinearMap.mulLeft A (u ^ (s + 1))), ?_, fun n hn => ?_⟩
  · rw [LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
  · obtain ⟨N, h1, h2⟩ := split (LinearMap.mulLeft A (u ^ (s + 1))) (LinearMap.mulLeft A (u ^ 1))
      (key _ _ rfl) (key _ _ (by omega)) n hn
    have h3 := h2 1
    have h4 := h1 1
    simp only [LinearMap.mulLeft_apply, mul_one, pow_one] at h3 h4
    have h5 : u * N 1 = 0 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, h3]
    have h7 : u ^ (s + 1) = 0 := by
      calc u ^ (s + 1) = u ^ (s + 1) * N 1 := h4.symm
        _ = u ^ s * (u * N 1) := by ring
        _ = 0 := by rw [h5, mul_zero]
    have h6 : AdjoinRoot.mk q (Polynomial.X ^ (s + 1)) = 0 := by
      rw [map_pow]; exact h7
    rw [AdjoinRoot.mk_eq_zero] at h6
    have := (pow_dvd_pow_iff (Polynomial.X_ne_zero (R := k)) Polynomial.not_isUnit_X).1 h6
    omega

/-- The matrix with rows (z, c x), (c y, z). -/
noncomputable def mat (k : Type) [Field k] (c : MvPolynomial (Fin 2) k) :
    (Fin 2 → OMA.S_mo_381274.Cone k) →ₗ[OMA.S_mo_381274.Cone k]
      (Fin 2 → OMA.S_mo_381274.Cone k) :=
  Matrix.toLin' !![⟨0, 1⟩, ⟨c * X 0, 0⟩; ⟨c * X 1, 0⟩, ⟨0, 1⟩]

theorem mat0 (k : Type) [Field k] (c : MvPolynomial (Fin 2) k) (v) :
    mat k c v 0 = ⟨0, 1⟩ * v 0 + ⟨c * X 0, 0⟩ * v 1 := by
  simp [mat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mat1 (k : Type) [Field k] (c : MvPolynomial (Fin 2) k) (v) :
    mat k c v 1 = ⟨c * X 1, 0⟩ * v 0 + ⟨0, 1⟩ * v 1 := by
  simp [mat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matker (k : Type) [Field k] (c : MvPolynomial (Fin 2) k) (hc : c * c = 1) :
    LinearMap.ker (mat k c) = LinearMap.range (mat k (-c)) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [mat0] at h0
    have e1 := congrArg QuadraticAlgebra.re h0
    have e2 := congrArg QuadraticAlgebra.im h0
    simp at e1 e2
    have e3 : X 1 * (v 0).im + c * (v 1).re = 0 := by
      apply mul_left_cancel₀ (X_ne_zero (R := k) (0 : Fin 2))
      linear_combination e1
    refine ⟨![⟨(v 0).im, 0⟩, ⟨(v 1).im, 0⟩], ?_⟩
    funext i
    fin_cases i
    · change mat k (-c) _ 0 = v 0
      rw [mat0]
      ext1
      · simp; linear_combination -e2
      · simp
    · change mat k (-c) _ 1 = v 1
      rw [mat1]
      ext1
      · simp; linear_combination (-c) * e3 + (v 1).re * hc
      · simp
  · rintro ⟨w, rfl⟩
    funext i
    fin_cases i
    · change mat k c _ 0 = 0
      rw [mat0, mat0, mat1]
      ext1
      · simp; linear_combination (-(X 0 * X 1 * (w 0).re)) * hc
      · simp; linear_combination (-(X 0 * X 1 * (w 0).im)) * hc
    · change mat k c _ 1 = 0
      rw [mat1, mat0, mat1]
      ext1
      · simp; linear_combination (-(X 0 * X 1 * (w 1).re)) * hc
      · simp; linear_combination (-(X 0 * X 1 * (w 1).im)) * hc

theorem cone (k : Type) [Field k] :
    ∃ M : Submodule (OMA.S_mo_381274.Cone k) (Fin 2 → OMA.S_mo_381274.Cone k), M.FG ∧
        ∀ n : ℕ, ¬ HasProjectiveDimensionLT (ModuleCat.of (OMA.S_mo_381274.Cone k) M) n := by
  refine ⟨LinearMap.range (mat k 1), ?_, fun n hn => ?_⟩
  · rw [LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
  · obtain ⟨N, h1, h2⟩ := split (mat k 1) (mat k (-1)) (matker k 1 (by ring))
      (by simpa using matker k (-1) (by ring)) n hn
    have h3 := congrFun (h1 (Pi.single 0 1)) 0
    have h4 := congrFun (h2 (Pi.single 0 1)) 0
    have h5 : mat k (-1) (Pi.single 0 1) = (⟨0, 1⟩ : OMA.S_mo_381274.Cone k) • Pi.single 0 1
        + (⟨-X 1, 0⟩ : OMA.S_mo_381274.Cone k) • Pi.single 1 1 := by
      funext i
      fin_cases i
      · change mat k (-1) _ 0 = _
        rw [mat0]; simp
      · change mat k (-1) _ 1 = _
        rw [mat1]; simp
    rw [h5, map_add, map_smul, map_smul] at h4
    rw [mat0, mat0] at h3
    have e3 := congrArg QuadraticAlgebra.im h3
    have e4 := congrArg QuadraticAlgebra.im h4
    simp at e3 e4
    have e3' := congrArg (MvPolynomial.eval (fun _ => (0 : k))) e3
    have e4' := congrArg (MvPolynomial.eval (fun _ => (0 : k))) e4
    simp only [map_add, map_mul, map_neg, map_one, map_zero, eval_X, zero_mul, neg_zero,
      add_zero] at e3' e4'
    rw [e4'] at e3'
    exact zero_ne_one e3'

theorem cX {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (m) :
    coeff m (p * (X 0 * X 1)) = if Finsupp.single 0 1 + Finsupp.single 1 1 ≤ m then
      coeff (m - (Finsupp.single 0 1 + Finsupp.single 1 1)) p else 0 := by
  have : (X 0 * X 1 : MvPolynomial (Fin 2) k) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul]
  rw [this, coeff_mul_monomial']
  simp

noncomputable def emb (k : Type) [Field k] :
    OMA.S_mo_381274.Cone k →+* MvPolynomial (Fin 2) k where
  toFun a := expand 2 a.re + expand 2 a.im * (X 0 * X 1)
  map_one' := by
    change expand 2 (1 : MvPolynomial (Fin 2) k) + expand 2 0 * _ = 1
    simp
  map_zero' := by
    change expand 2 (0 : MvPolynomial (Fin 2) k) + expand 2 0 * _ = 0
    simp
  map_add' a b := by simp; ring
  map_mul' a b := by simp; ring

theorem emb_apply (k : Type) [Field k] (a : OMA.S_mo_381274.Cone k) :
  emb k a = expand 2 a.re + expand 2 a.im * (X 0 * X 1) := rfl

theorem dv {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (m) (h : coeff m (expand 2 p) ≠ 0) (i) :
    2 ∣ m i := by
  by_contra hi
  exact h (coeff_expand_of_not_dvd _ hi)

theorem emb_inj (k : Type) [Field k] : Function.Injective (emb k) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  rw [emb_apply] at h
  have h1 : a.re = 0 := by
    ext m
    have h2 := congrArg (coeff (2 • m)) h
    rw [coeff_add, coeff_expand_smul _ (by norm_num), cX] at h2
    split_ifs at h2 with hle
    · have : coeff (2 • m - (Finsupp.single 0 1 + Finsupp.single 1 1)) (expand 2 a.im) = 0 := by
        by_contra hne
        have h3 := dv _ _ hne 0
        have h4 := hle 0
        simp at h3 h4
        omega
      rw [this] at h2
      simpa using h2
    · simpa using h2
  rw [h1, map_zero, zero_add] at h
  have h5 := (mul_eq_zero.1 h).resolve_right (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  have h6 : a.im = 0 := by
    ext m
    have h2 := congrArg (coeff (2 • m)) h5
    rwa [coeff_expand_smul _ (by norm_num)] at h2
  ext1
  · exact h1
  · exact h6

theorem emb_range (k : Type) [Field k] (p : MvPolynomial (Fin 2) k) :
    p ∈ Set.range (emb k) ↔ ∀ m ∈ p.support, Even (m 0 + m 1) := by
  constructor
  · rintro ⟨a, rfl⟩ m hm
    rw [mem_support_iff, emb_apply, coeff_add, cX] at hm
    by_cases h : coeff m (expand 2 a.re) = 0
    · rw [h, zero_add] at hm
      split_ifs at hm with hle
      · have h0 := dv _ _ hm 0
        have h1 := dv _ _ hm 1
        have h2 := hle 0
        have h3 := hle 1
        simp at h0 h1 h2 h3
        rw [Nat.even_iff]
        omega
      · exact absurd rfl hm
    · have h0 := dv _ _ h 0
      have h1 := dv _ _ h 1
      rw [Nat.even_iff]
      omega
  · intro h
    change p ∈ (emb k).range
    rw [p.as_sum]
    refine Subring.sum_mem _ fun m hm => ?_
    have he := h m hm
    rw [Nat.even_iff] at he
    let d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => m i / 2)
    rcases Nat.mod_two_eq_zero_or_one (m 0) with h0 | h0
    · refine ⟨⟨monomial d (coeff m p), 0⟩, ?_⟩
      rw [emb_apply]
      have : 2 • d = m := by
        ext i
        fin_cases i <;> simp [d] <;> omega
      simp [expand_monomial, this]
    · refine ⟨⟨0, monomial d (coeff m p)⟩, ?_⟩
      rw [emb_apply]
      have : 2 • d + (Finsupp.single 0 1 + Finsupp.single 1 1) = m := by
        ext i
        fin_cases i <;> simp [d] <;> omega
      simp [expand_monomial, X, monomial_mul, this]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_381274.main := by
  exact ⟨fun k _ => ⟨⟨OMA_Helpers.emb k, OMA_Helpers.emb_inj k, OMA_Helpers.emb_range k⟩,
    OMA_Helpers.cone k⟩, fun k _ r hr => OMA_Helpers.fat k r hr⟩
