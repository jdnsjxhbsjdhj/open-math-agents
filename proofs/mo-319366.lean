import OMAStatements.S_mo_319366
import Mathlib

namespace Aux319366
open OMA.S_mo_319366 CategoryTheory Matrix

lemma quat_empty (x : Quat ℝ) : False := by
  obtain ⟨I, J, hI, hJ, hIJ⟩ := x
  have a1 := congrFun (congrFun hI 0) 0
  have a2 := congrFun (congrFun hI 0) 1
  have a3 := congrFun (congrFun hI 1) 0
  have b1 := congrFun (congrFun hJ 0) 0
  have b2 := congrFun (congrFun hJ 0) 1
  have b3 := congrFun (congrFun hJ 1) 0
  have c1 := congrFun (congrFun hIJ 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3 b1 b2 b3 c1
  have hb : I 0 1 ≠ 0 := by
    intro h
    rw [h] at a1
    nlinarith [mul_self_nonneg (I 0 0)]
  have h0 : I 0 1 * J 0 1 * (I 0 0 * J 0 0 + I 0 1 * J 1 0 + (J 0 0 * I 0 0 + J 0 1 * I 1 0)) = 0 := by
    rw [c1]
    ring
  have h1 : (I 0 1 * J 0 0 - J 0 1 * I 0 0) ^ 2 + I 0 1 ^ 2 + J 0 1 ^ 2 = 0 := by
    linear_combination I 0 1 ^ 2 * b1 + J 0 1 ^ 2 * a1 - h0
  have h2 : 0 < I 0 1 ^ 2 := by positivity
  nlinarith [sq_nonneg (I 0 1 * J 0 0 - J 0 1 * I 0 0), sq_nonneg (J 0 1)]

lemma cover_id {k : Type} [Field k] (A : CommAlgCat.{0} k) : IsCover (𝟙 A) := RingHom.FaithfullyFlat.of_bijective Function.bijective_id

lemma forall_local (k : Type) [Field k] (F : CommAlgCat.{0} k ⥤ Grpd.{0, 0}) (h : Nonempty (F.obj (CommAlgCat.of k k))) (H : ForAllPoints F) : LocallyPointed F :=
  ⟨_, 𝟙 _, h.some, cover_id _, H _⟩

lemma spec_empty : IsEmpty (specComplex.obj (CommAlgCat.of ℝ ℝ)) := by
  refine ⟨fun x => ?_⟩
  let f : CommAlgCat.of ℝ ℂ ⟶ CommAlgCat.of ℝ ℝ := Discrete.as x
  let g : ℂ →ₐ[ℝ] ℝ := f.hom
  have h : g Complex.I * g Complex.I = -1 := by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (g Complex.I)]

lemma cover_nontrivial {k : Type} [Field k] {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (h : IsCover φ) (hA : Nontrivial A) : Nontrivial B :=
  (RingHom.FaithfullyFlat.injective h).nontrivial

lemma spec_not : ¬ LocallyPointed specComplex := by
  rintro ⟨A, φ, s, hφ, hconn, _⟩
  have hA : Nontrivial A := cover_nontrivial φ hφ (inferInstanceAs (Nontrivial ℝ))
  let f : CommAlgCat.of ℝ ℂ ⟶ A := Discrete.as s
  let c : CommAlgCat.of ℝ ℂ ⟶ CommAlgCat.of ℝ ℂ := CommAlgCat.ofHom Complex.conjAe.toAlgHom
  let t : specComplex.obj A := (⟨c ≫ f⟩ : Discrete (CommAlgCat.of ℝ ℂ ⟶ A))
  obtain ⟨B, ψ, hψ, ⟨g⟩⟩ := hconn A (𝟙 A) s t
  have hB : Nontrivial B := cover_nontrivial ψ hψ hA
  have e : f ≫ ψ = (c ≫ f) ≫ ψ := Discrete.eq_of_hom g
  let q : ℂ →ₐ[ℝ] B := (f ≫ ψ).hom
  have h1 : q Complex.I = q (Complex.conjAe Complex.I) := congrArg (fun m : CommAlgCat.of ℝ ℂ ⟶ B => m.hom Complex.I) e
  rw [Complex.conjAe_coe, Complex.conj_I, map_neg] at h1
  have h2 : q (2 * Complex.I) = 0 := by
    rw [two_mul, map_add]
    nth_rw 2 [h1]
    exact add_neg_cancel _
  have h3 : (2 * Complex.I) = 0 := q.toRingHom.injective (h2.trans (map_zero q).symm)
  simp at h3
end Aux319366

namespace Aux319366
open OMA.S_mo_319366 CategoryTheory Matrix

section alg
variable {B : Type} [CommRing B]

/-- the standard action, for a square root j of -1 -/
def std (j : B) (hj : j * j = -1) : Quat B where
  I := !![j, 0; 0, -j]
  J := !![0, -1; 1, 0]
  hI := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hj]
  hJ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  hIJ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp

lemma trace_zero (h2 : IsUnit (2 : B)) (I J : Matrix (Fin 2) (Fin 2) B) (hJ : J * J = -1) (hIJ : I * J = -(J * I)) : I 1 1 = - I 0 0 := by
  have h1 : I = J * I * J := by
    have : J * I * J = -(I * J * J) := by rw [hIJ, neg_mul, neg_neg]
    rw [this, mul_assoc, hJ, mul_neg, mul_one, neg_neg]
  have h3 : I.trace = - I.trace := by
    conv_lhs => rw [h1, trace_mul_comm, ← mul_assoc, hJ, neg_mul, one_mul, trace_neg]
  have h4 : (2 : B) * I.trace = 0 := by linear_combination h3
  have h5 := (h2.mul_right_eq_zero).1 h4
  rw [trace_fin_two] at h5
  linear_combination h5

/-- coefficients of the quadratic form -/
def D1 (x : Quat B) (j : B) : B := x.J 1 0 * (1 - j * x.I 0 0) + x.J 0 0 * j * x.I 1 0
/-- coefficients of the quadratic form -/
def D2 (x : Quat B) (j : B) : B := x.J 0 0 * j * x.I 0 1 - x.J 0 1 * (1 + j * x.I 0 0)
/-- coefficients of the quadratic form -/
def D12 (x : Quat B) (j : B) : B := - x.J 1 0 * j * x.I 0 1 - x.J 0 0 * (1 + j * x.I 0 0)

lemma rels (h2 : IsUnit (2 : B)) (x : Quat B) : x.I 1 1 = - x.I 0 0 ∧ x.J 1 1 = - x.J 0 0 ∧ x.I 0 0 ^ 2 + x.I 0 1 * x.I 1 0 = -1 ∧
    x.J 0 0 ^ 2 + x.J 0 1 * x.J 1 0 = -1 ∧ 2 * x.I 0 0 * x.J 0 0 + x.I 0 1 * x.J 1 0 + x.I 1 0 * x.J 0 1 = 0 := by
  have a1 := congrFun (congrFun x.hI 0) 0
  have b1 := congrFun (congrFun x.hJ 0) 0
  have c1 := congrFun (congrFun x.hIJ 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 b1 c1
  refine ⟨trace_zero h2 _ _ x.hJ x.hIJ, trace_zero h2 _ _ x.hI (by rw [x.hIJ, neg_neg]), ?_, ?_, ?_⟩
  · linear_combination a1
  · linear_combination b1
  · linear_combination c1

lemma D_unit (h2 : IsUnit (2 : B)) (x : Quat B) (j : B) (hj : j * j = -1) : (4 : B) =
    (4 * x.J 0 0 ^ 2 * D2 x j - 4 * x.J 0 1 - x.J 0 1 * (x.J 0 1 * D1 x j - x.J 1 0 * D2 x j)) * D1 x j +
    (4 * x.J 1 0 + x.J 1 0 * (x.J 0 1 * D1 x j - x.J 1 0 * D2 x j)) * D2 x j := by
  obtain ⟨-, -, e1, e2, e3⟩ := rels h2 x
  have h1 : 2 * x.J 0 0 * D12 x j = 2 + (x.J 0 1 * D1 x j - x.J 1 0 * D2 x j) := by
    simp only [D1, D2, D12]
    linear_combination (-2) * e2 - x.J 0 0 * j * e3
  have h3 : D12 x j ^ 2 = D1 x j * D2 x j := by
    simp only [D1, D2, D12]
    linear_combination (x.J 1 0 ^ 2 * x.I 0 1 ^ 2 + 2 * x.J 1 0 * x.I 0 1 * x.J 0 0 * x.I 0 0 + x.J 0 0 ^ 2 * x.I 0 0 ^ 2 - x.J 1 0 * x.J 0 1 * x.I 0 0 ^ 2 +
        x.J 1 0 * x.J 0 0 * x.I 0 0 * x.I 0 1 + x.J 0 0 * x.I 1 0 * x.J 0 1 * x.I 0 0 - x.J 0 0 ^ 2 * x.I 1 0 * x.I 0 1) * hj +
      (x.J 0 0 * j - x.J 1 0 * x.I 0 1 - x.J 0 0 * x.I 0 0) * e3 + (x.J 0 0 ^ 2 + x.J 0 1 * x.J 1 0) * e1
  linear_combination (- (2 * x.J 0 0 * D12 x j + 2 + (x.J 0 1 * D1 x j - x.J 1 0 * D2 x j))) * h1 + 4 * x.J 0 0 ^ 2 * h3

/-- a conjugation with the standard action -/
lemma conj (h2 : IsUnit (2 : B)) (x : Quat B) (j : B) (hj : j * j = -1) (w0 w1 : B) (hw : IsUnit (D1 x j * w0 ^ 2 + 2 * D12 x j * w0 * w1 + D2 x j * w1 ^ 2)) :
    Nonempty (std j hj ⟶ x) := by
  obtain ⟨t1, t2, e1, e2, e3⟩ := rels h2 x
  let P : Matrix (Fin 2) (Fin 2) B := 1 - j • x.I
  let W0 : Matrix (Fin 2) (Fin 2) B := !![w0, 0; w1, 0]
  let W1 : Matrix (Fin 2) (Fin 2) B := !![0, w0; 0, w1]
  have hP : x.I * P = j • P := by
    simp only [P, mul_sub, mul_one, mul_smul_comm, x.hI, smul_sub, smul_smul, hj, neg_smul, one_smul, smul_neg, sub_neg_eq_add]
    exact add_comm _ _
  let g : Matrix (Fin 2) (Fin 2) B := P * W0 + x.J * (P * W1)
  have hdet : g.det = 2 * (D1 x j * w0 ^ 2 + 2 * D12 x j * w0 * w1 + D2 x j * w1 ^ 2) := by
    rw [det_fin_two]
    simp only [g, P, W0, W1, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, t1, t2, D1, D2, D12]
    linear_combination w0 ^ 2 * (- j ^ 2 * x.I 1 0 * e3 + x.J 1 0 * j ^ 2 * e1 - x.J 1 0 * hj) +
      w1 ^ 2 * (j ^ 2 * x.I 0 1 * e3 - x.J 0 1 * j ^ 2 * e1 + x.J 0 1 * hj) +
      w0 * w1 * ((2 * j + 2 * j ^ 2 * x.I 0 0) * e3 - 2 * x.J 0 0 * j ^ 2 * e1 + 2 * x.J 0 0 * hj)
  have hu : IsUnit g.det := by
    rw [hdet]
    exact h2.mul hw
  refine ⟨⟨GeneralLinearGroup.mk'' g hu, ?_, ?_⟩⟩
  · change g * !![j, 0; 0, -j] = x.I * g
    have a1 : W0 * !![j, 0; 0, -j] = j • W0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [W0, mul_comm]
    have a2 : W1 * !![j, 0; 0, -j] = -(j • W1) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [W1, mul_comm]
    have a3 : x.I * (x.J * (P * W1)) = -(j • (x.J * (P * W1))) := by
      rw [← mul_assoc, x.hIJ, neg_mul, mul_assoc, ← mul_assoc x.I, hP, smul_mul_assoc, mul_smul_comm]
    simp only [g]
    rw [add_mul, mul_add, a3, mul_assoc, a1, mul_assoc, mul_assoc, a2, ← mul_assoc x.I, hP]
    simp only [mul_neg, mul_smul_comm, smul_mul_assoc]
  · change g * !![0, -1; 1, 0] = x.J * g
    have a1 : W0 * !![0, -1; 1, 0] = -W1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [W0, W1]
    have a2 : W1 * !![0, -1; 1, 0] = W0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [W0, W1]
    simp only [g]
    rw [add_mul, mul_add, ← mul_assoc x.J x.J, x.hJ, mul_assoc, a1, mul_assoc, mul_assoc, a2]
    simp only [mul_neg, neg_mul, one_mul]
    exact add_comm _ _

lemma aut_std (h2 : IsUnit (2 : B)) (j : B) (hj : j * j = -1) (f : std j hj ⟶ std j hj) : f.1.1 = scalar (Fin 2) (f.1.1 0 0) ∧ IsUnit (f.1.1 0 0) := by
  have h1 : f.1.1 * !![j, 0; 0, -j] = !![j, 0; 0, -j] * f.1.1 := f.2.1
  have h3 : f.1.1 * !![0, -1; 1, 0] = !![0, -1; 1, 0] * f.1.1 := f.2.2
  have hd : IsUnit f.1.1.det := (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit f.1)
  generalize f.1.1 = g at *
  have a1 := congrFun (congrFun h1 0) 1
  have b1 := congrFun (congrFun h3 0) 0
  have b2 := congrFun (congrFun h3 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 b1 b2
  have c1 : g 0 1 = 0 := by
    apply (h2.mul_right_eq_zero).1
    linear_combination j * a1 + 2 * g 0 1 * hj
  have c2 : g 1 0 = 0 := by linear_combination b1 - c1
  have hs : g = scalar (Fin 2) (g 0 0) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [c1, c2, b2]
  refine ⟨hs, ?_⟩
  rw [det_fin_two, c1, zero_mul, sub_zero] at hd
  exact isUnit_of_mul_isUnit_left hd
end alg
end Aux319366

namespace Aux319366
open OMA.S_mo_319366 CategoryTheory Matrix

lemma cover_id' {k : Type} [Field k] (A : CommAlgCat.{0} k) : IsCover (𝟙 A) := RingHom.FaithfullyFlat.of_bijective Function.bijective_id

lemma flat_prod (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro P Q _ _ _ _ f hf
  have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := M) f hf
  have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := N) f hf
  have key : ∀ z, TensorProduct.prodRight R R Q M N (LinearMap.rTensor (M × N) f z) =
      (LinearMap.prodMap (LinearMap.rTensor M f) (LinearMap.rTensor N f)) (TensorProduct.prodRight R R P M N z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul p x => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  apply (TensorProduct.prodRight R R P M N).injective
  apply h1.prodMap h2
  exact (key x).symm.trans ((congrArg _ hxy).trans (key y))

lemma cover_two (B : Type) [CommRing B] [Algebra ℝ B] (d1 d2 a1 a2 : B) (h : IsUnit (a1 * d1 + a2 * d2)) :
    (algebraMap B (Localization.Away d1 × Localization.Away d2)).FaithfullyFlat := by
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  have f1 : Module.Flat B (Localization.Away d1) := IsLocalization.flat _ (Submonoid.powers d1)
  have f2 : Module.Flat B (Localization.Away d2) := IsLocalization.flat _ (Submonoid.powers d2)
  have := flat_prod B (Localization.Away d1) (Localization.Away d2)
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  have hp : d1 ∉ p.asIdeal ∨ d2 ∉ p.asIdeal := by
    by_contra hn
    push Not at hn
    exact p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hn.1) (Ideal.mul_mem_left _ _ hn.2)) h)
  rcases hp with hp | hp
  · obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away d1))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ d1]
      exact hp
    exact ⟨PrimeSpectrum.comap (RingHom.fst _ _) q, hq⟩
  · obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away d2))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ d2]
      exact hp
    exact ⟨PrimeSpectrum.comap (RingHom.snd _ _) q, hq⟩

lemma two_unit (B : Type) [CommRing B] [Algebra ℝ B] : IsUnit (2 : B) := by
  have := (IsUnit.mk0 (2 : ℝ) two_ne_zero).map (algebraMap ℝ B)
  rwa [map_ofNat] at this

lemma std_map {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') (j : B) (hj : j * j = -1) (j' : B') (hj' : j' * j' = -1) (h : φ j = j') :
    (Quat.map φ).obj (std j hj) = std j' hj' := by
  subst h
  have h1 : φ.mapMatrix !![j, 0; 0, -j] = !![φ j, 0; 0, -φ j] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have h2 : φ.mapMatrix !![0, -1; 1, 0] = !![0, -1; 1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  simp only [Quat.map, std, Quat.mk.injEq]
  exact ⟨h1, h2⟩

lemma D_map {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') (x : Quat B) (j : B) :
    D1 ((Quat.map φ).obj x) (φ j) = φ (D1 x j) ∧ D2 ((Quat.map φ).obj x) (φ j) = φ (D2 x j) := by
  constructor <;> simp [D1, D2, Quat.map]

lemma local_std (B : CommAlgCat.{0} ℝ) (j : B) (hj : j * j = -1) (x : Quat B) :
    ∃ (B' : CommAlgCat.{0} ℝ) (ψ : B ⟶ B'), IsCover ψ ∧ ∀ (j' : B') (hj' : j' * j' = -1), ψ.hom j = j' → Nonempty (std j' hj' ⟶ (Quat.map ψ.hom.toRingHom).obj x) := by
  let L1 := Localization.Away (D1 x j)
  let L2 := Localization.Away (D2 x j)
  let ψ : (B : Type) →ₐ[ℝ] (L1 × L2) := IsScalarTower.toAlgHom ℝ B (L1 × L2)
  refine ⟨CommAlgCat.of ℝ (L1 × L2), CommAlgCat.ofHom ψ, ?_, ?_⟩
  · have h4 : IsUnit (4 : B) := by
      have := (two_unit B).mul (two_unit B)
      norm_num at this
      exact this
    rw [D_unit (two_unit B) x j hj] at h4
    exact cover_two B _ _ _ _ h4
  · intro j' hj' h
    obtain ⟨e1, e2⟩ := D_map ψ.toRingHom x j
    subst h
    refine conj (two_unit (L1 × L2)) ((Quat.map ψ.toRingHom).obj x) (ψ j) hj' ((1, 0) : L1 × L2) ((0, 1) : L1 × L2) ?_
    have e1' : D1 ((Quat.map ψ.toRingHom).obj x) (ψ j) = (algebraMap B L1 (D1 x j), algebraMap B L2 (D1 x j)) := e1
    have e2' : D2 ((Quat.map ψ.toRingHom).obj x) (ψ j) = (algebraMap B L1 (D2 x j), algebraMap B L2 (D2 x j)) := e2
    rw [e1', e2', Prod.isUnit_iff]
    constructor
    · simpa using IsLocalization.Away.algebraMap_isUnit (S := L1) (D1 x j)
    · simpa using IsLocalization.Away.algebraMap_isUnit (S := L2) (D2 x j)

lemma cover_comp {k : Type} [Field k] {A B C : CommAlgCat.{0} k} (φ : A ⟶ B) (ψ : B ⟶ C) (h1 : IsCover φ) (h2 : IsCover ψ) : IsCover (φ ≫ ψ) :=
  RingHom.FaithfullyFlat.stableUnderComposition _ _ h1 h2

lemma quat_conn : LocallyConnected quatGerbe (CommAlgCat.of ℝ ℂ) := by
  intro B φ x y
  let j : B := φ.hom Complex.I
  have hj : j * j = -1 := by
    change φ.hom Complex.I * φ.hom Complex.I = -1
    rw [← map_mul]
    refine (congrArg φ.hom Complex.I_mul_I).trans ?_
    rw [map_neg, map_one]
  obtain ⟨B1, ψ1, c1, h1⟩ := local_std B j hj x
  have hj1 : ψ1.hom j * ψ1.hom j = -1 := by rw [← map_mul, hj, map_neg, map_one]
  obtain ⟨g1⟩ := h1 _ hj1 rfl
  obtain ⟨B2, ψ2, c2, h2⟩ := local_std B1 (ψ1.hom j) hj1 ((Quat.map ψ1.hom.toRingHom).obj y)
  have hj2 : ψ2.hom (ψ1.hom j) * ψ2.hom (ψ1.hom j) = -1 := by rw [← map_mul, hj1, map_neg, map_one]
  obtain ⟨g2⟩ := h2 _ hj2 rfl
  have e := std_map ψ2.hom.toRingHom (ψ1.hom j) hj1 _ hj2 rfl
  have g3 : std (ψ2.hom (ψ1.hom j)) hj2 ⟶ (Quat.map ψ2.hom.toRingHom).obj ((Quat.map ψ1.hom.toRingHom).obj x) :=
    eqToHom e.symm ≫ (Quat.map ψ2.hom.toRingHom).map g1
  exact ⟨B2, ψ1 ≫ ψ2, cover_comp _ _ c1 c2, ⟨(Groupoid.inv g3 ≫ g2 : (Quat.map ψ2.hom.toRingHom).obj ((Quat.map ψ1.hom.toRingHom).obj x) ⟶
    (Quat.map ψ2.hom.toRingHom).obj ((Quat.map ψ1.hom.toRingHom).obj y))⟩⟩

lemma eqToHom_val {B : Type} [CommRing B] {x y : Quat B} (h : x = y) : (eqToHom h).1 = 1 := by
  subst h
  rfl

/-- scalar automorphisms -/
def scal {B : Type} [CommRing B] (x : Quat B) (c : Bˣ) : x ⟶ x :=
  ⟨Units.map (scalar (Fin 2) : B →+* Matrix (Fin 2) (Fin 2) B).toMonoidHom c, (scalar_commute (c : B) (fun _ => Commute.all _ _) x.I).eq, (scalar_commute (c : B) (fun _ => Commute.all _ _) x.J).eq⟩

/-- the ring of the multiplicative group -/
abbrev HH : Type := Localization.Away (Polynomial.X : Polynomial ℂ)

lemma quat_aff : AffineAutomorphisms quatGerbe (CommAlgCat.of ℝ ℂ) (std Complex.I Complex.I_mul_I) := by
  let η : ℂ →ₐ[ℝ] HH := IsScalarTower.toAlgHom ℝ ℂ HH
  have ht : IsUnit (algebraMap (Polynomial ℂ) HH Polynomial.X) := IsLocalization.Away.algebraMap_isUnit _
  refine ⟨CommAlgCat.of ℝ HH, CommAlgCat.ofHom η, scal ((Quat.map η.toRingHom).obj (std Complex.I Complex.I_mul_I)) ht.unit, ?_⟩
  intro B φ v
  let j : B := φ.hom Complex.I
  have hj : j * j = -1 := by
    change φ.hom Complex.I * φ.hom Complex.I = -1
    rw [← map_mul]
    refine (congrArg φ.hom Complex.I_mul_I).trans ?_
    rw [map_neg, map_one]
  have e0 : (Quat.map φ.hom.toRingHom).obj (std Complex.I Complex.I_mul_I) = std j hj := std_map _ _ _ _ _ rfl
  let v0 : (Quat.map φ.hom.toRingHom).obj (std Complex.I Complex.I_mul_I) ⟶ (Quat.map φ.hom.toRingHom).obj (std Complex.I Complex.I_mul_I) := v
  let v' : std j hj ⟶ std j hj := eqToHom e0.symm ≫ v0 ≫ eqToHom e0
  have hv' : v'.1 = v0.1 := by
    change (eqToHom e0).1 * v0.1 * (eqToHom e0.symm).1 = _
    rw [eqToHom_val, eqToHom_val, one_mul, mul_one]
  obtain ⟨s1, s2⟩ := aut_std (two_unit B) j hj v'
  rw [hv'] at s1 s2
  let w : B := v0.1.1 0 0
  -- the condition on a map from HH to B in terms of the image of the coordinate
  have cond : ∀ ψ : CommAlgCat.of ℝ HH ⟶ B, CommAlgCat.ofHom η ≫ ψ = φ →
      ((∃ e : (res quatGerbe ψ).obj ((res quatGerbe (CommAlgCat.ofHom η)).obj (std Complex.I Complex.I_mul_I)) = (res quatGerbe φ).obj (std Complex.I Complex.I_mul_I),
        (res quatGerbe ψ).map (scal ((Quat.map η.toRingHom).obj (std Complex.I Complex.I_mul_I)) ht.unit) ≫ eqToHom e = eqToHom e ≫ v) ↔
        ψ.hom (algebraMap (Polynomial ℂ) HH Polynomial.X) = w) := by
    rintro ψ hψ
    let q : (HH : Type) →+* B := ψ.hom.toRingHom
    let a := (Quat.map q).map (scal ((Quat.map η.toRingHom).obj (std Complex.I Complex.I_mul_I)) ht.unit)
    have ha : a.1.1 = scalar (Fin 2) (q (algebraMap (Polynomial ℂ) HH Polynomial.X)) := by
      change q.mapMatrix (scalar (Fin 2) (algebraMap (Polynomial ℂ) HH Polynomial.X)) = _
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    have key : ∀ e : (Quat.map q).obj ((Quat.map η.toRingHom).obj (std Complex.I Complex.I_mul_I)) = (Quat.map φ.hom.toRingHom).obj (std Complex.I Complex.I_mul_I),
        a ≫ eqToHom e = eqToHom e ≫ v0 ↔ a.1 = v0.1 := by
      intro e
      have h1 : (a ≫ eqToHom e).1 = a.1 := (congrArg (· * a.1) (eqToHom_val e)).trans (one_mul _)
      have h2 : (eqToHom e ≫ v0).1 = v0.1 := (congrArg (v0.1 * ·) (eqToHom_val e)).trans (mul_one _)
      constructor
      · intro h
        rw [← h1, ← h2, h]
      · intro h
        exact Subtype.ext (h1.trans (h.trans h2.symm))
    constructor
    · rintro ⟨e, he⟩
      have h1 : a.1 = v0.1 := (key e).1 he
      have h2 := congrFun (congrFun (congrArg (fun g : GL (Fin 2) B => g.1) h1) 0) 0
      have h3 : a.1.1 0 0 = v0.1.1 0 0 := h2
      rw [ha] at h3
      have h4 : q (algebraMap (Polynomial ℂ) HH Polynomial.X) = v0.1.1 0 0 := by simpa using h3
      exact h4
    · intro h
      have e : (Quat.map q).obj ((Quat.map η.toRingHom).obj (std Complex.I Complex.I_mul_I)) = (Quat.map φ.hom.toRingHom).obj (std Complex.I Complex.I_mul_I) := by
        subst hψ
        rfl
      refine ⟨e, (key e).2 (Units.ext ?_)⟩
      rw [ha, s1]
      exact congrArg _ h
  -- the map
  let p : Polynomial ℂ →+* B := Polynomial.eval₂RingHom φ.hom.toRingHom w
  have hp : p Polynomial.X = w := Polynomial.eval₂_X _ _
  have hpu : IsUnit (p Polynomial.X) := by rw [hp]; exact s2
  let ψ0 : HH →+* B := IsLocalization.Away.lift Polynomial.X hpu
  have h0 : ∀ f, ψ0 (algebraMap (Polynomial ℂ) HH f) = p f := fun f => IsLocalization.Away.lift_eq _ _ f
  have h1 : ∀ c : ℂ, ψ0 (algebraMap ℂ HH c) = φ.hom c := by
    intro c
    have : algebraMap ℂ HH c = algebraMap (Polynomial ℂ) HH (Polynomial.C c) := IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) HH c
    rw [this, h0]
    exact Polynomial.eval₂_C _ _
  let ψ1 : HH →ₐ[ℝ] B := { ψ0 with
    commutes' := fun r => by
      change ψ0 (algebraMap ℝ HH r) = _
      rw [IsScalarTower.algebraMap_apply ℝ ℂ HH, h1]
      exact φ.hom.commutes r }
  let ψ : CommAlgCat.of ℝ HH ⟶ B := CommAlgCat.ofHom ψ1
  have hψ : CommAlgCat.ofHom η ≫ ψ = φ := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro c
    exact h1 c
  refine ⟨ψ, ⟨hψ, (cond ψ hψ).2 ((h0 _).trans hp)⟩, ?_⟩
  rintro χ ⟨hχ, hχ'⟩
  have h2 := (cond χ hχ).1 hχ'
  apply CommAlgCat.hom_ext
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℂ))
  apply Polynomial.ringHom_ext
  · intro c
    have h3 : χ.hom (algebraMap ℂ HH c) = φ.hom c := congrArg (fun m : CommAlgCat.of ℝ ℂ ⟶ B => m.hom c) hχ
    have h4 : algebraMap ℂ HH c = algebraMap (Polynomial ℂ) HH (Polynomial.C c) := IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) HH c
    rw [h4] at h3
    have h5 := h1 c
    rw [h4] at h5
    exact h3.trans h5.symm
  · exact h2.trans ((h0 _).trans hp).symm

lemma quat_local : LocallyPointed quatGerbe := by
  refine ⟨CommAlgCat.of ℝ ℂ, CommAlgCat.ofHom (Algebra.ofId ℝ ℂ), std Complex.I Complex.I_mul_I, ?_, quat_conn, quat_aff⟩
  exact RingHom.faithfullyFlat_algebraMap_iff.2 (inferInstance : Module.FaithfullyFlat ℝ ℂ)
end Aux319366

open OMA.S_mo_319366 Aux319366 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_319366.main :=
  ⟨⟨⟨quat_empty⟩, fun s => (quat_empty s).elim, quat_local⟩, ⟨spec_empty, fun s => (spec_empty.false s).elim, spec_not⟩, forall_local⟩
