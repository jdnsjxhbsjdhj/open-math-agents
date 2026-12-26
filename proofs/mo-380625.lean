import OMAStatements.S_mo_380625
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.WittVector.Compare

namespace MO380625Proof
open OMA.S_mo_380625

abbrev AlgCl3 : Type := PadicAlgCl 3
abbrev Cp3 : Type := ℂ_[3]
abbrev Gal3 (L : IntermediateField ℚ_[3] AlgCl3) : Type := AlgCl3 ≃ₐ[L] AlgCl3
abbrev G3 : Type := Gal3 (⊥ : IntermediateField ℚ_[3] AlgCl3)

/-! ### Part 1A: Isometric Galois action on `PadicAlgCl 3` and `ℂ_[3]` -/

lemma algEquiv_Qp_of_gal {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (q : ℚ_[3]) :
    g (algebraMap ℚ_[3] AlgCl3 q) = algebraMap ℚ_[3] AlgCl3 q :=
  g.commutes (algebraMap ℚ_[3] L q)

noncomputable def galToQpEquiv {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) :
    AlgCl3 ≃ₐ[ℚ_[3]] AlgCl3 :=
  { g.toRingEquiv with commutes' := algEquiv_Qp_of_gal g }

lemma norm_gal_eq {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (x : AlgCl3) :
    ‖g x‖ = ‖x‖ := by
  have hmin : minpoly ℚ_[3] ((galToQpEquiv g) x) = minpoly ℚ_[3] x := by
    have hx : IsIntegral ℚ_[3] x := Algebra.IsIntegral.isIntegral x
    refine (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) ?_
      (minpoly.monic hx)).symm
    have hae : Polynomial.aeval ((galToQpEquiv g) x) (minpoly ℚ_[3] x) =
        (galToQpEquiv g) (Polynomial.aeval x (minpoly ℚ_[3] x)) :=
      (Polynomial.aeval_algHom_apply (galToQpEquiv g).toAlgHom x (minpoly ℚ_[3] x))
    rw [hae, minpoly.aeval, map_zero]
  change spectralValue (minpoly ℚ_[3] ((galToQpEquiv g) x)) = spectralValue (minpoly ℚ_[3] x)
  rw [hmin]

lemma extend_algHom_to_G3 {E : IntermediateField ℚ_[3] AlgCl3} (φ : E →ₐ[ℚ_[3]] AlgCl3) :
    ∃ g : G3, ∀ y : E, g (y : AlgCl3) = φ y := by
  let ψ0 : AlgCl3 →ₐ[ℚ_[3]] AlgCl3 := φ.liftNormal AlgCl3
  let g0 : AlgCl3 ≃ₐ[ℚ_[3]] AlgCl3 :=
    AlgEquiv.ofBijective ψ0 (Algebra.IsAlgebraic.algHom_bijective ψ0)
  let g : G3 :=
    { g0.toRingEquiv with
      commutes' := fun b => by
        obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp b.2
        have hb : (algebraMap (⊥ : IntermediateField ℚ_[3] AlgCl3) AlgCl3) b =
            algebraMap ℚ_[3] AlgCl3 q := hq.symm
        change g0 ((algebraMap (⊥ : IntermediateField ℚ_[3] AlgCl3) AlgCl3) b) = _
        rw [hb]; exact g0.commutes q }
  exact ⟨g, fun y => φ.liftNormal_commutes AlgCl3 y⟩

lemma extend_algHom_to_Gal3 (L : IntermediateField ℚ_[3] AlgCl3)
    (E : IntermediateField L AlgCl3) (φ : E →ₐ[L] AlgCl3) :
    ∃ g : Gal3 L, ∀ y : E, g (y : AlgCl3) = φ y := by
  have _ : Algebra.IsAlgebraic L AlgCl3 :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[3]) L (A := AlgCl3)
  have _ : Normal L AlgCl3 := Normal.tower_top_of_normal ℚ_[3] L AlgCl3
  let ψL : AlgCl3 →ₐ[L] AlgCl3 := φ.liftNormal AlgCl3
  exact ⟨AlgEquiv.ofBijective ψL (Algebra.IsAlgebraic.algHom_bijective ψL),
    fun y => φ.liftNormal_commutes AlgCl3 y⟩

lemma norm_algMap_eq (q : ℚ_[3]) : ‖algebraMap ℚ_[3] AlgCl3 q‖ = ‖q‖ :=
  PadicAlgCl.norm_extends 3 q

lemma isometry_gal {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) :
    Isometry (g : AlgCl3 → AlgCl3) :=
  AddMonoidHomClass.isometry_of_norm g.toRingEquiv.toAddMonoidHom (norm_gal_eq g)

lemma uniformContinuous_gal {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) :
    UniformContinuous (g : AlgCl3 → AlgCl3) :=
  (isometry_gal g).uniformContinuous

lemma continuous_gal {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) :
    Continuous (g : AlgCl3 → AlgCl3) :=
  (isometry_gal g).continuous

lemma cpMap_coe {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (x : AlgCl3) :
    UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (x : Cp3) = ((g x : AlgCl3) : Cp3) :=
  UniformSpace.Completion.map_coe (uniformContinuous_gal g) x

noncomputable def cpRingHom {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) :
    Cp3 →+* Cp3 :=
  UniformSpace.Completion.mapRingHom (g : AlgCl3 →+* AlgCl3) (continuous_gal g)

lemma cpMap_zero {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) :
    UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (0 : Cp3) = 0 :=
  (cpRingHom g).map_zero

lemma cpMap_one {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) :
    UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (1 : Cp3) = 1 :=
  (cpRingHom g).map_one

lemma cpMap_add {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (z w : Cp3) :
    UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (z + w) =
      UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z +
        UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) w :=
  (cpRingHom g).map_add z w

lemma cpMap_sub {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (z w : Cp3) :
    UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (z - w) =
      UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z -
        UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) w :=
  (cpRingHom g).map_sub z w

lemma cpMap_mul {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (z w : Cp3) :
    UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (z * w) =
      UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z *
        UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) w :=
  (cpRingHom g).map_mul z w

lemma cpMap_comp {L : IntermediateField ℚ_[3] AlgCl3} (g₁ g₂ : Gal3 L) (z : Cp3) :
    UniformSpace.Completion.map (g₁ : AlgCl3 → AlgCl3)
      (UniformSpace.Completion.map (g₂ : AlgCl3 → AlgCl3) z) =
      UniformSpace.Completion.map ((g₁ * g₂ : Gal3 L) : AlgCl3 → AlgCl3) z :=
  congr_fun (UniformSpace.Completion.map_comp (uniformContinuous_gal g₁)
    (uniformContinuous_gal g₂)) z

lemma cpMap_norm {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (z : Cp3) :
    ‖UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z‖ = ‖z‖ := by
  refine UniformSpace.Completion.induction_on z ?_ ?_
  · exact isClosed_eq
      (continuous_norm.comp UniformSpace.Completion.continuous_map) continuous_norm
  · intro a
    rw [cpMap_coe, PadicComplex.norm_extends, PadicComplex.norm_extends, norm_gal_eq]

lemma cpMap_qp {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (q : ℚ_[3]) :
    UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (q : Cp3) = (q : Cp3) := by
  have hq : (q : Cp3) = ((algebraMap ℚ_[3] AlgCl3 q : AlgCl3) : Cp3) := rfl
  rw [hq, cpMap_coe, algEquiv_Qp_of_gal g]

lemma ultrametric_alg (x y : AlgCl3) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean 3 x y

lemma ultrametric_sub_alg (x y : AlgCl3) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using ultrametric_alg x (-y)

lemma ultrametric_cp (x y : Cp3) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicComplex.isNonarchimedean 3 x y

lemma ultrametric_sub_cp (x y : Cp3) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using ultrametric_cp x (-y)

lemma norm_add_eq_max_of_ne_alg {x y : AlgCl3} (h : ‖x‖ ≠ ‖y‖) :
    ‖x + y‖ = max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h

lemma norm_finset_sum_le_alg {ι : Type*} (s : Finset ι) (f : ι → AlgCl3) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ultrametric_alg _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma norm_finset_sum_le_cp {ι : Type*} (s : Finset ι) (f : ι → Cp3) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ultrametric_cp _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 1B: Coherent `3`-power roots of unity and Eisenstein irreducibility of `Φ_{3^n}` -/

lemma exists_prim_third_root : ∃ ω : AlgCl3, IsPrimitiveRoot ω 3 := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial AlgCl3).degree ≠ 0 := by
    have h1 : (Polynomial.X : Polynomial AlgCl3).degree <
        (Polynomial.X ^ 2 : Polynomial AlgCl3).degree := by simp
    have h2 : (1 : Polynomial AlgCl3).degree <
        (Polynomial.X ^ 2 + Polynomial.X : Polynomial AlgCl3).degree := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt h1]; simp
    rw [Polynomial.degree_add_eq_left_of_degree_lt h2,
      Polynomial.degree_add_eq_left_of_degree_lt h1]
    simp
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  have hr0 : r ^ 2 + r + 1 = 0 := by simpa [Polynomial.IsRoot] using hr
  have hr3 : r ^ 3 = 1 := sub_eq_zero.mp (by
    calc r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) := by ring
      _ = 0 := by rw [hr0, mul_zero])
  have hr1 : r ≠ 1 := by intro h; rw [h] at hr0; norm_num at hr0
  refine ⟨r, IsPrimitiveRoot.mk_of_lt r (by omega) hr3 ?_⟩
  intro k hk0 hk3 hkr
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact hr1 (by simpa using hkr)
  · have h1 : r = 1 := by
      have hr0' : r ≠ 0 := by intro h; rw [h] at hr3; norm_num at hr3
      calc r = r ^ 3 * (r ^ 2)⁻¹ := by field_simp
        _ = 1 := by rw [hr3, hkr]; simp
    exact hr1 h1

lemma exists_cube_root (a : AlgCl3) : ∃ b : AlgCl3, b ^ 3 = a := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C a : Polynomial AlgCl3) (by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 3)]; norm_num)
  exact ⟨b, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hb)⟩

noncomputable def zeta3 : ℕ → AlgCl3
  | 0 => 1
  | 1 => Classical.choose exists_prim_third_root
  | n + 2 => Classical.choose (exists_cube_root (zeta3 (n + 1)))

lemma zeta3_zero : zeta3 0 = 1 := rfl

lemma zeta3_one_prim : IsPrimitiveRoot (zeta3 1) 3 :=
  Classical.choose_spec exists_prim_third_root

lemma zeta3_cube (n : ℕ) : zeta3 (n + 1) ^ 3 = zeta3 n := by
  cases n with
  | zero => exact zeta3_one_prim.pow_eq_one
  | succ k => exact Classical.choose_spec (exists_cube_root (zeta3 (k + 1)))

lemma zeta3_pow_add (m d : ℕ) : zeta3 (m + d) ^ (3 ^ d) = zeta3 m := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', pow_mul, ← add_assoc, zeta3_cube, ih]

lemma zeta3_pow_sub {m n : ℕ} (h : m ≤ n) : zeta3 n ^ (3 ^ (n - m)) = zeta3 m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [add_tsub_cancel_left] using zeta3_pow_add m d

lemma isPrimitiveRoot_zeta3 (n : ℕ) : IsPrimitiveRoot (zeta3 n) (3 ^ n) := by
  induction n with
  | zero => simp [zeta3]
  | succ n ih =>
    cases n with
    | zero => simpa using zeta3_one_prim
    | succ k =>
      refine ⟨by rw [pow_succ', pow_mul, zeta3_cube]; exact ih.pow_eq_one, ?_⟩
      intro l hl
      have h1 : zeta3 (k + 1) ^ l = 1 := by
        rw [← zeta3_cube (k + 1), ← pow_mul, mul_comm, pow_mul, hl, one_pow]
      obtain ⟨m, rfl⟩ := ih.dvd_of_pow_eq_one l h1
      have hz1 : zeta3 1 ^ m = 1 := by
        have hz : zeta3 (k + 2) ^ (3 ^ (k + 1)) = zeta3 1 := by
          simpa [show 1 + (k + 1) = k + 2 by omega] using zeta3_pow_add 1 (k + 1)
        rw [← hz, ← pow_mul]; exact hl
      obtain ⟨t, rfl⟩ := zeta3_one_prim.dvd_of_pow_eq_one m hz1
      exact ⟨t, by ring⟩

lemma zeta3_pow_eq_one (n : ℕ) : zeta3 n ^ (3 ^ n) = 1 :=
  (isPrimitiveRoot_zeta3 n).pow_eq_one

lemma norm_zeta3 (n : ℕ) : ‖zeta3 n‖ = 1 := by
  have h : ‖zeta3 n‖ ^ (3 ^ n) = 1 := by
    rw [← norm_pow, zeta3_pow_eq_one, norm_one]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity) |>.mp h

noncomputable def phi3Poly (n : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (2 * 3 ^ n) + Polynomial.X ^ (3 ^ n) + 1

lemma aeval_phi3Poly_zeta3 (n : ℕ) :
    Polynomial.aeval (zeta3 (n + 1)) (phi3Poly n) = 0 := by
  have h1 : zeta3 (n + 1) ^ (3 ^ n) = zeta3 1 := by
    simpa [add_comm] using zeta3_pow_add 1 n
  have hcube : zeta3 1 ^ 3 - 1 = 0 := sub_eq_zero.mpr zeta3_one_prim.pow_eq_one
  have hne : zeta3 1 - 1 ≠ 0 := sub_ne_zero.mpr (zeta3_one_prim.ne_one (by omega))
  have hfac : zeta3 1 ^ 3 - 1 = (zeta3 1 - 1) * (zeta3 1 ^ 2 + zeta3 1 + 1) := by ring
  have hsum : zeta3 1 ^ 2 + zeta3 1 + 1 = 0 :=
    (mul_eq_zero.mp (hfac ▸ hcube)).resolve_left hne
  simp only [phi3Poly, map_add, map_pow, map_one, Polynomial.aeval_X]
  rw [show 2 * 3 ^ n = 3 ^ n * 2 by ring, pow_mul, h1, hsum]

noncomputable def shiftPhi3 (n : ℕ) : Polynomial ℤ_[3] :=
  ((phi3Poly n).comp (Polynomial.X + 1)).map (Int.castRingHom ℤ_[3])

lemma phi3Poly_monic (n : ℕ) : (phi3Poly n).Monic := by
  unfold phi3Poly
  have hpos : 0 < 3 ^ n := by positivity
  have hdeg1 : (Polynomial.X ^ (3 ^ n) : Polynomial ℤ).degree <
      (Polynomial.X ^ (2 * 3 ^ n) : Polynomial ℤ).degree := by
    simp only [Polynomial.degree_X_pow]; exact_mod_cast (show 3 ^ n < 2 * 3 ^ n by omega)
  refine ((Polynomial.monic_X_pow (2 * 3 ^ n)).add_of_left hdeg1).add_of_left ?_
  rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg1, Polynomial.degree_one,
    Polynomial.degree_X_pow]
  exact_mod_cast (show 0 < 2 * 3 ^ n by omega)

lemma phi3Poly_natDegree (n : ℕ) : (phi3Poly n).natDegree = 2 * 3 ^ n := by
  unfold phi3Poly
  have hpos : 0 < 3 ^ n := by positivity
  have h1 : (Polynomial.X ^ (3 ^ n) : Polynomial ℤ).natDegree <
      (Polynomial.X ^ (2 * 3 ^ n) : Polynomial ℤ).natDegree := by
    simp only [Polynomial.natDegree_X_pow]; omega
  have h2 : (1 : Polynomial ℤ).natDegree <
      (Polynomial.X ^ (2 * 3 ^ n) + Polynomial.X ^ (3 ^ n) : Polynomial ℤ).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_one,
      Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

lemma shiftPhi3_monic (n : ℕ) : (shiftPhi3 n).Monic := by
  have hX1 : (Polynomial.X + 1 : Polynomial ℤ).Monic := Polynomial.monic_X_add_C 1
  have hdeg : (Polynomial.X + 1 : Polynomial ℤ).natDegree = 1 :=
    Polynomial.natDegree_X_add_C (1 : ℤ)
  exact ((phi3Poly_monic n).comp hX1 (by rw [hdeg]; omega)).map (Int.castRingHom ℤ_[3])

lemma shiftPhi3_natDegree (n : ℕ) : (shiftPhi3 n).natDegree = 2 * 3 ^ n := by
  have hX1 : (Polynomial.X + 1 : Polynomial ℤ).Monic := Polynomial.monic_X_add_C 1
  have hdeg : (Polynomial.X + 1 : Polynomial ℤ).natDegree = 1 :=
    Polynomial.natDegree_X_add_C (1 : ℤ)
  have hmc : ((phi3Poly n).comp (Polynomial.X + 1)).Monic :=
    (phi3Poly_monic n).comp hX1 (by rw [hdeg]; omega)
  rw [shiftPhi3, hmc.natDegree_map, Polynomial.natDegree_comp, phi3Poly_natDegree, hdeg, mul_one]

lemma shiftPhi3_mod3 (n : ℕ) :
    ((phi3Poly n).comp (Polynomial.X + 1)).map (Int.castRingHom (ZMod 3)) =
      Polynomial.X ^ (2 * 3 ^ n) := by
  have hfrob : ∀ k : ℕ, (Polynomial.X + 1 : Polynomial (ZMod 3)) ^ (3 ^ k) =
      Polynomial.X ^ (3 ^ k) + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, add_pow_char, one_pow, ← pow_mul]
  rw [Polynomial.map_comp]
  simp only [phi3Poly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.one_comp]
  rw [show 2 * 3 ^ n = 3 ^ n * 2 by ring, pow_mul, hfrob n]
  have hchar : (3 : Polynomial (ZMod 3)) = 0 := by
    rw [← Nat.cast_ofNat (R := Polynomial (ZMod 3)), CharP.cast_eq_zero (Polynomial (ZMod 3)) 3]
  have h23 : 3 ^ n * 2 = 2 * 3 ^ n := by ring
  have hexp : (Polynomial.X ^ 3 ^ n + 1 : Polynomial (ZMod 3)) ^ 2 +
      (Polynomial.X ^ 3 ^ n + 1) + 1 =
      Polynomial.X ^ (3 ^ n * 2) + 3 * Polynomial.X ^ 3 ^ n + 3 := by ring
  rw [hexp, h23, hchar, zero_mul, add_zero, add_zero]

lemma shiftPhi3_coeff_zero (n : ℕ) : (shiftPhi3 n).coeff 0 = 3 := by
  rw [shiftPhi3, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp]
  simp [phi3Poly]

lemma shiftPhi3_dvd_coeff (n : ℕ) {j : ℕ} (hj : j < 2 * 3 ^ n) :
    (3 : ℤ_[3]) ∣ (shiftPhi3 n).coeff j := by
  have hm := congr_arg (fun P => Polynomial.coeff P j) (shiftPhi3_mod3 n)
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, if_neg (ne_of_lt hj)] at hm
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hm
  refine ⟨(c : ℤ_[3]), ?_⟩
  rw [shiftPhi3, Polynomial.coeff_map, hc, map_mul]; simp

lemma shiftPhi3_irreducible_Qp (n : ℕ) :
    Irreducible ((shiftPhi3 n).map (algebraMap ℤ_[3] ℚ_[3])) := by
  have hp3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := PadicInt.norm_p
  have hprime : (Ideal.span {(3 : ℤ_[3])}).IsPrime :=
    (PadicInt.maximalIdeal_eq_span_p (p := 3)) ▸
      (IsLocalRing.maximalIdeal.isMaximal ℤ_[3]).isPrime
  have heis : (shiftPhi3 n).IsEisensteinAt (Ideal.span {(3 : ℤ_[3])}) := {
    leading := by
      rw [(shiftPhi3_monic n).leadingCoeff, Ideal.mem_span_singleton]
      rintro ⟨u, hu⟩
      have hd := congr_arg (fun z : ℤ_[3] => ‖z‖) hu
      simp only [norm_one, norm_mul, hp3] at hd
      have := PadicInt.norm_le_one u
      nlinarith
    mem := fun {k} hk => by
      rw [shiftPhi3_natDegree] at hk
      exact Ideal.mem_span_singleton.mpr (shiftPhi3_dvd_coeff n hk)
    notMem := by
      rw [shiftPhi3_coeff_zero, sq, Ideal.span_singleton_mul_span_singleton,
        Ideal.mem_span_singleton]
      rintro ⟨u, hu⟩
      have hd := congr_arg (fun z : ℤ_[3] => ‖z‖) hu
      simp only [norm_mul, hp3] at hd
      have := PadicInt.norm_le_one u
      nlinarith }
  have hirr : Irreducible (shiftPhi3 n) :=
    heis.irreducible hprime (shiftPhi3_monic n).isPrimitive
      (by rw [shiftPhi3_natDegree]; positivity)
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    (shiftPhi3_monic n).isPrimitive).mp hirr

lemma phi3Poly_irreducible_Qp (n : ℕ) :
    Irreducible ((phi3Poly n).map (Int.castRingHom ℚ_[3])) := by
  have hmap : (shiftPhi3 n).map (algebraMap ℤ_[3] ℚ_[3]) =
      ((phi3Poly n).map (Int.castRingHom ℚ_[3])).comp (Polynomial.X + 1) := by
    rw [shiftPhi3, Polynomial.map_map, Polynomial.map_comp]
    have hrh : (algebraMap ℤ_[3] ℚ_[3]).comp (Int.castRingHom ℤ_[3]) = Int.castRingHom ℚ_[3] :=
      RingHom.ext_int _ _
    simp only [hrh, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  have hirr := shiftPhi3_irreducible_Qp n
  rw [hmap] at hirr
  let e : Polynomial ℚ_[3] ≃+* Polynomial ℚ_[3] := {
    toFun := fun P => P.comp (Polynomial.X + 1)
    invFun := fun P => P.comp (Polynomial.X - 1)
    left_inv := fun P => by simp [Polynomial.comp_assoc]
    right_inv := fun P => by simp [Polynomial.comp_assoc]
    map_mul' := fun P Q => Polynomial.mul_comp P Q _
    map_add' := fun P Q => Polynomial.add_comp }
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr

/-! ### Part 1C: Exact valuation of `π_{n+1} = ζ_{n+1} - 1` and power-basis norm on `K_{n+1}` -/

noncomputable def pi3 (n : ℕ) : AlgCl3 := zeta3 (n + 1) - 1

lemma aeval_map_intCast (z : AlgCl3) (P : Polynomial ℤ) :
    Polynomial.aeval z (P.map (Int.castRingHom ℚ_[3])) = Polynomial.aeval z P := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap ℚ_[3] AlgCl3).comp (Int.castRingHom ℚ_[3]) = algebraMap ℤ AlgCl3 :=
    RingHom.ext_int _ _
  rw [this, ← Polynomial.aeval_def]

lemma aeval_shiftPhi3_pi3 (n : ℕ) :
    Polynomial.aeval (pi3 n) ((shiftPhi3 n).map (algebraMap ℤ_[3] ℚ_[3])) = 0 := by
  have h : (shiftPhi3 n).map (algebraMap ℤ_[3] ℚ_[3]) =
      ((phi3Poly n).comp (Polynomial.X + 1)).map (Int.castRingHom ℚ_[3]) := by
    rw [shiftPhi3, Polynomial.map_map,
      show (algebraMap ℤ_[3] ℚ_[3]).comp (Int.castRingHom ℤ_[3]) = Int.castRingHom ℚ_[3] from
        RingHom.ext_int _ _]
  rw [h, aeval_map_intCast, Polynomial.aeval_comp]
  simpa [pi3] using aeval_phi3Poly_zeta3 n

lemma minpoly_pi3 (n : ℕ) :
    minpoly ℚ_[3] (pi3 n) = (shiftPhi3 n).map (algebraMap ℤ_[3] ℚ_[3]) :=
  (minpoly.eq_of_irreducible_of_monic (shiftPhi3_irreducible_Qp n) (aeval_shiftPhi3_pi3 n)
    ((shiftPhi3_monic n).map _)).symm

lemma minpoly_zeta3_succ (n : ℕ) :
    minpoly ℚ_[3] (zeta3 (n + 1)) = (phi3Poly n).map (Int.castRingHom ℚ_[3]) := by
  refine (minpoly.eq_of_irreducible_of_monic (phi3Poly_irreducible_Qp n) ?_
    ((phi3Poly_monic n).map _)).symm
  rw [aeval_map_intCast]
  exact aeval_phi3Poly_zeta3 n

lemma norm_pi3_pow (n : ℕ) : ‖pi3 n‖ ^ (2 * 3 ^ n) = (3 : ℝ)⁻¹ := by
  set d := 2 * 3 ^ n
  have hd_pos : 0 < d := by positivity
  have h3_alg : ‖(3 : AlgCl3)‖ = (3 : ℝ)⁻¹ := by
    rw [show (3 : AlgCl3) = algebraMap ℚ_[3] AlgCl3 (3 : ℚ_[3]) from (map_ofNat _ 3).symm,
      norm_algMap_eq]
    exact Padic.norm_p (p := 3)
  have hcoeff_norm : ∀ j < d, ‖(algebraMap ℤ_[3] ℚ_[3] ((shiftPhi3 n).coeff j))‖ ≤ (3 : ℝ)⁻¹ := by
    intro j hj
    obtain ⟨u, hu⟩ := shiftPhi3_dvd_coeff n hj
    change ‖((shiftPhi3 n).coeff j : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹
    rw [hu, PadicInt.coe_mul, norm_mul]
    have hp : ‖((3 : ℤ_[3]) : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p
    have hu1 : ‖(u : ℚ_[3])‖ ≤ 1 := PadicInt.norm_le_one u
    rw [hp]
    exact mul_le_of_le_one_right (by positivity) hu1
  have hsum0 : pi3 n ^ d + ∑ j ∈ Finset.range d,
      algebraMap ℚ_[3] AlgCl3 (algebraMap ℤ_[3] ℚ_[3] ((shiftPhi3 n).coeff j)) * pi3 n ^ j = 0 := by
    have hae := aeval_shiftPhi3_pi3 n
    rw [Polynomial.aeval_eq_sum_range] at hae
    have hdeg : ((shiftPhi3 n).map (algebraMap ℤ_[3] ℚ_[3])).natDegree = d := by
      rw [(shiftPhi3_monic n).natDegree_map, shiftPhi3_natDegree]
    rw [hdeg, Finset.sum_range_succ, add_comm] at hae
    have hlead : ((shiftPhi3 n).map (algebraMap ℤ_[3] ℚ_[3])).coeff d = 1 := by
      rw [← hdeg]; exact ((shiftPhi3_monic n).map _).leadingCoeff
    simp only [hlead, Algebra.smul_def, map_one, one_mul, Polynomial.coeff_map] at hae
    exact hae
  have hpi_lt : ‖pi3 n‖ < 1 := by
    by_contra hge
    push Not at hge
    have htail : ‖∑ j ∈ Finset.range d,
        algebraMap ℚ_[3] AlgCl3 (algebraMap ℤ_[3] ℚ_[3] ((shiftPhi3 n).coeff j)) *
          pi3 n ^ j‖ ≤ (3 : ℝ)⁻¹ * ‖pi3 n‖ ^ d := by
      refine norm_finset_sum_le_alg _ _ (by positivity) ?_
      intro j hj
      rw [Finset.mem_range] at hj
      rw [norm_mul, norm_algMap_eq, norm_pow]
      refine mul_le_mul (hcoeff_norm j hj)
        (pow_le_pow_right₀ hge (le_of_lt hj)) (by positivity) (by positivity)
    have heq : ‖pi3 n‖ ^ d = ‖∑ j ∈ Finset.range d,
        algebraMap ℚ_[3] AlgCl3 (algebraMap ℤ_[3] ℚ_[3] ((shiftPhi3 n).coeff j)) *
          pi3 n ^ j‖ := by
      rw [← norm_pow, eq_neg_of_add_eq_zero_left hsum0, norm_neg]
    have hpos : 0 < ‖pi3 n‖ ^ d := pow_pos (by linarith) d
    linarith
  have hpi_pos : 0 < ‖pi3 n‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((isPrimitiveRoot_zeta3 (n + 1)).ne_one
      (by have : 3 ≤ 3 ^ (n + 1) := le_self_pow₀ (by omega) (by omega); omega)))
  have hsplit : ∑ j ∈ Finset.range d,
      algebraMap ℚ_[3] AlgCl3 (algebraMap ℤ_[3] ℚ_[3] ((shiftPhi3 n).coeff j)) * pi3 n ^ j =
      (3 : AlgCl3) + ∑ j ∈ (Finset.range d).erase 0,
        algebraMap ℚ_[3] AlgCl3 (algebraMap ℤ_[3] ℚ_[3] ((shiftPhi3 n).coeff j)) *
          pi3 n ^ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hd_pos)]
    congr 1
    simp only [shiftPhi3_coeff_zero, pow_zero, mul_one]
    exact (map_ofNat (algebraMap ℚ_[3] AlgCl3) 3).symm
  have hmid : ‖∑ j ∈ (Finset.range d).erase 0,
      algebraMap ℚ_[3] AlgCl3 (algebraMap ℤ_[3] ℚ_[3] ((shiftPhi3 n).coeff j)) *
        pi3 n ^ j‖ ≤ (3 : ℝ)⁻¹ * ‖pi3 n‖ := by
    refine norm_finset_sum_le_alg _ _ (by positivity) ?_
    intro j hj
    have hj0 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj)
    have hjd : j < d := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    rw [norm_mul, norm_algMap_eq, norm_pow]
    refine mul_le_mul (hcoeff_norm j hjd) ?_ (by positivity) (by positivity)
    simpa using pow_le_pow_of_le_one hpi_pos.le hpi_lt.le hj0
  have hmid_lt : ‖∑ j ∈ (Finset.range d).erase 0,
      algebraMap ℚ_[3] AlgCl3 (algebraMap ℤ_[3] ℚ_[3] ((shiftPhi3 n).coeff j)) *
        pi3 n ^ j‖ < ‖(3 : AlgCl3)‖ := by
    rw [h3_alg]
    exact hmid.trans_lt (mul_lt_of_lt_one_right (by positivity) hpi_lt)
  have heq : ‖pi3 n ^ d‖ = ‖(3 : AlgCl3) + ∑ j ∈ (Finset.range d).erase 0,
      algebraMap ℚ_[3] AlgCl3 (algebraMap ℤ_[3] ℚ_[3] ((shiftPhi3 n).coeff j)) *
        pi3 n ^ j‖ := by
    rw [← hsplit, eq_neg_of_add_eq_zero_left hsum0, norm_neg]
  rw [← norm_pow, heq, norm_add_eq_max_of_ne_alg (ne_of_gt hmid_lt),
    max_eq_left hmid_lt.le, h3_alg]

lemma norm_pi3 (n : ℕ) : ‖pi3 n‖ = (3 : ℝ) ^ (-(1 / (2 * 3 ^ n : ℝ))) := by
  have hpos : 0 < ‖pi3 n‖ := by
    by_contra h
    have h0 : ‖pi3 n‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    have := norm_pi3_pow n
    rw [h0, zero_pow (by positivity)] at this
    norm_num at this
  have hrhs_pos : (0 : ℝ) < (3 : ℝ) ^ (-(1 / (2 * 3 ^ n : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hd : 0 < 2 * 3 ^ n := by positivity
  refine (pow_left_inj₀ hpos.le hrhs_pos.le hd.ne').mp ?_
  rw [norm_pi3_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hexp : -(1 / (2 * 3 ^ n : ℝ)) * ((2 * 3 ^ n : ℕ) : ℝ) = -1 := by
    have hne : (2 * 3 ^ n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rw [hexp, Real.rpow_neg_one]

lemma norm_pi3_lt_one (n : ℕ) : ‖pi3 n‖ < 1 := by
  rw [norm_pi3]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    rw [neg_lt_zero]; positivity)

lemma norm_pi3_pos (n : ℕ) : 0 < ‖pi3 n‖ := by
  rw [norm_pi3]; exact Real.rpow_pos_of_pos (by norm_num) _

lemma padic_norm_eq_zpow {q : ℚ_[3]} (hq : q ≠ 0) : ∃ m : ℤ, ‖q‖ = (3 : ℝ) ^ m :=
  ⟨-q.valuation, Padic.norm_eq_zpow_neg_valuation hq⟩

lemma norm_term_ne_of_ne (n : ℕ) {i j : ℕ} (hi : i < 2 * 3 ^ n) (hj : j < 2 * 3 ^ n)
    (hij : i ≠ j) {ci cj : ℚ_[3]} (hci : ci ≠ 0) :
    ‖algebraMap ℚ_[3] AlgCl3 ci * pi3 n ^ i‖ ≠
      ‖algebraMap ℚ_[3] AlgCl3 cj * pi3 n ^ j‖ := by
  by_cases hcj : cj = 0
  · simp only [hcj, map_zero, zero_mul, norm_zero, norm_mul, norm_pow, ne_eq]
    refine mul_ne_zero ?_ (pow_ne_zero i (norm_pi3_pos n).ne')
    rw [norm_algMap_eq]
    exact norm_ne_zero_iff.mpr hci
  · intro heq
    obtain ⟨mi, hmi⟩ := padic_norm_eq_zpow hci
    obtain ⟨mj, hmj⟩ := padic_norm_eq_zpow hcj
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_algMap_eq, norm_algMap_eq, hmi, hmj] at heq
    have hpow := congr_arg (fun r : ℝ => r ^ (2 * 3 ^ n)) heq
    simp only [mul_pow] at hpow
    have hz_ij : ∀ m : ℤ, ((3 : ℝ) ^ m) ^ (2 * 3 ^ n) = (3 : ℝ) ^ (m * (2 * 3 ^ n : ℕ)) :=
      fun m => (zpow_mul (3 : ℝ) m (2 * 3 ^ n : ℕ)).symm.trans (by simp)
    have hpi_ij : ∀ k : ℕ, (‖pi3 n‖ ^ k) ^ (2 * 3 ^ n) = (3 : ℝ) ^ (-(k : ℤ)) := by
      intro k
      rw [← pow_mul, mul_comm k, pow_mul, norm_pi3_pow, inv_pow, ← zpow_natCast, zpow_neg]
    rw [hz_ij mi, hz_ij mj, hpi_ij i, hpi_ij j,
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at hpow
    have hexp : mi * (2 * 3 ^ n : ℕ) + -(i : ℤ) = mj * (2 * 3 ^ n : ℕ) + -(j : ℤ) :=
      zpow_right_injective₀ (by norm_num) (by norm_num) hpow
    set D : ℤ := ((2 * 3 ^ n : ℕ) : ℤ)
    have hdiff : (mi - mj) * D = (i : ℤ) - (j : ℤ) := by linarith
    have hltD : |(i : ℤ) - (j : ℤ)| < D := by
      rw [abs_lt]; constructor <;> omega
    rcases eq_or_ne (mi - mj) 0 with h0 | hne
    · rw [h0, zero_mul] at hdiff; omega
    · have hge : D ≤ |(mi - mj) * D| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < D)]
        exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hne)
      linarith [hdiff ▸ hge]

/-- Exact ultrametric power-basis norm on `K_{n+1} = ℚ_3(ζ_{3^{n+1}})`. -/
lemma norm_sum_pi3_ge (n : ℕ) (c : ℕ → ℚ_[3]) (k : ℕ) (hk : k < 2 * 3 ^ n) :
    ‖c k‖ * ‖pi3 n‖ ^ k ≤
      ‖∑ j ∈ Finset.range (2 * 3 ^ n), algebraMap ℚ_[3] AlgCl3 (c j) * pi3 n ^ j‖ := by
  have haux : ∀ (s : Finset ℕ), (∀ j ∈ s, j < 2 * 3 ^ n) →
      ∀ i ∈ s, ‖c i‖ * ‖pi3 n‖ ^ i ≤
        ‖∑ j ∈ s, algebraMap ℚ_[3] AlgCl3 (c j) * pi3 n ^ j‖ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => intro i hi; exact absurd hi (Finset.notMem_empty i)
    | insert a s ha ih =>
      have hsa : ∀ j ∈ s, j < 2 * 3 ^ n := fun j hj => hs j (Finset.mem_insert_of_mem hj)
      have ha_lt : a < 2 * 3 ^ n := hs a (Finset.mem_insert_self a s)
      by_cases hsum : s.Nonempty
      · have hmax : ∃ m ∈ s, ∀ j ∈ s,
            ‖algebraMap ℚ_[3] AlgCl3 (c j) * pi3 n ^ j‖ ≤
              ‖algebraMap ℚ_[3] AlgCl3 (c m) * pi3 n ^ m‖ :=
          s.exists_max_image _ hsum
        obtain ⟨m, hm, hm_max⟩ := hmax
        have hs_eq : ‖∑ j ∈ s, algebraMap ℚ_[3] AlgCl3 (c j) * pi3 n ^ j‖ =
            ‖algebraMap ℚ_[3] AlgCl3 (c m) * pi3 n ^ m‖ := by
          refine le_antisymm (norm_finset_sum_le_alg s _ (norm_nonneg _) hm_max) ?_
          have := ih hsa m hm
          rwa [norm_mul, norm_pow, norm_algMap_eq]
        have ham : a ≠ m := fun h => ha (h ▸ hm)
        rw [Finset.sum_insert ha]
        by_cases hca : c a = 0
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | his
          · simp [hca]
          · simpa [hca] using ih hsa i his
        · have hne : ‖algebraMap ℚ_[3] AlgCl3 (c a) * pi3 n ^ a‖ ≠
              ‖∑ j ∈ s, algebraMap ℚ_[3] AlgCl3 (c j) * pi3 n ^ j‖ := by
            rw [hs_eq]
            exact norm_term_ne_of_ne n ha_lt (hsa m hm) ham hca
          rw [norm_add_eq_max_of_ne_alg hne]
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | his
          · refine le_trans ?_ (le_max_left _ _)
            rw [norm_mul, norm_pow, norm_algMap_eq]
          · exact (ih hsa i his).trans (le_max_right _ _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hsum]
        intro i hi
        rcases Finset.mem_singleton.mp hi with rfl
        rw [Finset.sum_insert (Finset.notMem_empty i), Finset.sum_empty, add_zero,
          norm_mul, norm_pow, norm_algMap_eq]
  exact haux (Finset.range (2 * 3 ^ n)) (fun _ hj => Finset.mem_range.mp hj) k
    (Finset.mem_range.mpr hk)

lemma coeff_norm_le_one_of_sum_pi3_le_one (n : ℕ) (c : ℕ → ℚ_[3])
    (h : ‖∑ j ∈ Finset.range (2 * 3 ^ n), algebraMap ℚ_[3] AlgCl3 (c j) * pi3 n ^ j‖ ≤ 1)
    {k : ℕ} (hk : k < 2 * 3 ^ n) : ‖c k‖ ≤ 1 := by
  by_cases hck : c k = 0
  · simp [hck]
  · by_contra hgt
    push Not at hgt
    obtain ⟨m, hm⟩ := padic_norm_eq_zpow hck
    have hm1 : 1 ≤ m := by
      by_contra hle
      have : (3 : ℝ) ^ m ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      linarith
    have hge3 : (3 : ℝ) ≤ ‖c k‖ := by
      rw [hm]
      calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℤ) := (zpow_one 3).symm
        _ ≤ (3 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) hm1
    have hpi_gt : (3 : ℝ)⁻¹ < ‖pi3 n‖ ^ k := by
      have hp1 : ‖pi3 n‖ ^ (2 * 3 ^ n) = (3 : ℝ)⁻¹ := norm_pi3_pow n
      rw [← hp1]
      exact pow_lt_pow_right_of_lt_one₀ (norm_pi3_pos n) (norm_pi3_lt_one n) hk
    have hprod : 1 < ‖c k‖ * ‖pi3 n‖ ^ k := by
      calc (1 : ℝ) = 3 * (3 : ℝ)⁻¹ := by norm_num
        _ < 3 * ‖pi3 n‖ ^ k := mul_lt_mul_of_pos_left hpi_gt (by norm_num)
        _ ≤ ‖c k‖ * ‖pi3 n‖ ^ k :=
          mul_le_mul_of_nonneg_right hge3 (pow_nonneg (norm_pi3_pos n).le k)
    linarith [norm_sum_pi3_ge n c k hk]

/-! ### Part 1D: Cyclotomic fields `K_n`, Tate's normalized trace `R_m`, and Ax's Lemma -/

noncomputable def Kcyc (n : ℕ) : IntermediateField ℚ_[3] AlgCl3 :=
  IntermediateField.adjoin ℚ_[3] ({zeta3 n} : Set AlgCl3)

lemma Kcyc_mono {m n : ℕ} (h : m ≤ n) : Kcyc m ≤ Kcyc n := by
  rw [Kcyc, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, ← zeta3_pow_sub h]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[3] (zeta3 n)) _

lemma pi3_mem_Kcyc (n : ℕ) : pi3 n ∈ Kcyc (n + 1) :=
  sub_mem (IntermediateField.mem_adjoin_simple_self ℚ_[3] (zeta3 (n + 1))) (one_mem _)

lemma Kcyc_succ_eq_adjoin_pi3 (n : ℕ) :
    Kcyc (n + 1) = IntermediateField.adjoin ℚ_[3] ({pi3 n} : Set AlgCl3) := by
  refine le_antisymm ?_ ?_
  · rw [Kcyc, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have : zeta3 (n + 1) = pi3 n + 1 := by simp [pi3]
    rw [this]
    exact add_mem (IntermediateField.mem_adjoin_simple_self ℚ_[3] (pi3 n)) (one_mem _)
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact pi3_mem_Kcyc n

lemma isIntegral_pi3 (n : ℕ) : IsIntegral ℚ_[3] (pi3 n) :=
  ⟨(shiftPhi3 n).map (algebraMap ℤ_[3] ℚ_[3]), (shiftPhi3_monic n).map _, aeval_shiftPhi3_pi3 n⟩

lemma isIntegral_zeta3 (n : ℕ) : IsIntegral ℚ_[3] (zeta3 n) :=
  ⟨Polynomial.X ^ (3 ^ n) - 1, Polynomial.monic_X_pow_sub_C 1 (by positivity), by
    simp [zeta3_pow_eq_one]⟩

instance finiteDimensional_Kcyc (n : ℕ) : FiniteDimensional ℚ_[3] (Kcyc n) :=
  IntermediateField.adjoin.finiteDimensional (isIntegral_zeta3 n)

lemma finrank_Kcyc_succ (n : ℕ) : Module.finrank ℚ_[3] (Kcyc (n + 1)) = 2 * 3 ^ n := by
  rw [Kcyc, IntermediateField.adjoin.finrank (isIntegral_zeta3 (n + 1)),
    minpoly_zeta3_succ, (phi3Poly_monic n).natDegree_map, phi3Poly_natDegree]

lemma mem_Kcyc_succ_iff (n : ℕ) (a : AlgCl3) :
    a ∈ Kcyc (n + 1) ↔ ∃ c : ℕ → ℚ_[3],
      a = ∑ j ∈ Finset.range (2 * 3 ^ n), algebraMap ℚ_[3] AlgCl3 (c j) * pi3 n ^ j := by
  constructor
  · intro ha
    rw [Kcyc_succ_eq_adjoin_pi3] at ha
    let pb := IntermediateField.adjoin.powerBasis (isIntegral_pi3 n)
    have hdim : pb.dim = 2 * 3 ^ n := by
      change (minpoly ℚ_[3] (pi3 n)).natDegree = 2 * 3 ^ n
      rw [minpoly_pi3, (shiftPhi3_monic n).natDegree_map, shiftPhi3_natDegree]
    let a' : IntermediateField.adjoin ℚ_[3] ({pi3 n} : Set AlgCl3) := ⟨a, ha⟩
    have hrepr := pb.basis.sum_repr a'
    refine ⟨fun j => @dite _ (j < pb.dim) (Classical.propDecidable _)
      (fun hj => pb.basis.repr a' ⟨j, hj⟩) (fun _ => 0), ?_⟩
    have hval : (a' : AlgCl3) = ∑ i : Fin pb.dim,
        algebraMap ℚ_[3] AlgCl3 (pb.basis.repr a' i) * pi3 n ^ (i : ℕ) := by
      have hv := congr_arg Subtype.val hrepr.symm
      rw [AddSubmonoidClass.coe_finsetSum] at hv
      refine hv.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [SetLike.val_smul, Algebra.smul_def, PowerBasis.coe_basis]; rfl
    change (a' : AlgCl3) = _
    rw [hval, ← hdim, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dif_pos i.2]
  · rintro ⟨c, rfl⟩
    refine sum_mem fun j _ => mul_mem ?_ (pow_mem (pi3_mem_Kcyc n) j)
    exact (Kcyc (n + 1)).algebraMap_mem (c j)

/-- Any integral element (`‖a‖ ≤ 1`) of `K_{n+1}` lies in `ℤ_3[ζ_{3^{n+1}}]`. -/
lemma int_Kcyc_eq_sum_zeta3 (n : ℕ) {a : AlgCl3} (ha : a ∈ Kcyc (n + 1)) (hnorm : ‖a‖ ≤ 1) :
    ∃ b : ℕ → ℤ_[3],
      a = ∑ j ∈ Finset.range (2 * 3 ^ n),
        algebraMap ℚ_[3] AlgCl3 (b j : ℚ_[3]) * zeta3 (n + 1) ^ j := by
  obtain ⟨c, rfl⟩ := (mem_Kcyc_succ_iff n a).mp ha
  have hc : ∀ j < 2 * 3 ^ n, ‖c j‖ ≤ 1 := fun j hj =>
    coeff_norm_le_one_of_sum_pi3_le_one n c hnorm hj
  let d : ℕ → ℤ_[3] := fun j =>
    @dite _ (j < 2 * 3 ^ n) (Classical.propDecidable _)
      (fun hj => ⟨c j, hc j hj⟩) (fun _ => 0)
  let P : Polynomial ℤ_[3] := ∑ j ∈ Finset.range (2 * 3 ^ n),
    Polynomial.C (d j) * (Polynomial.X - 1) ^ j
  have hdeg : ∀ j ∈ Finset.range (2 * 3 ^ n),
      (Polynomial.C (d j) * (Polynomial.X - 1 : Polynomial ℤ_[3]) ^ j).natDegree < 2 * 3 ^ n := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
    refine Polynomial.natDegree_pow_le.trans_lt ?_
    have : (Polynomial.X - 1 : Polynomial ℤ_[3]).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C 1
    rw [this, mul_one]; exact hj
  refine ⟨fun k => P.coeff k, ?_⟩
  have hP_eq : P = ∑ k ∈ Finset.range (2 * 3 ^ n), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    ext k
    conv_rhs => rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ x : ℕ, (Polynomial.C (P.coeff x) * Polynomial.X ^ x).coeff k =
        if x = k then P.coeff x else 0 := fun x => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkx : k = x
      · rw [if_pos hkx, if_pos hkx.symm, mul_one]
      · rw [if_neg hkx, if_neg (Ne.symm hkx), mul_zero]
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_ite_eq']
    by_cases hk : k < 2 * 3 ^ n
    · rw [if_pos (Finset.mem_range.mpr hk)]
    · rw [if_neg (by simpa only [Finset.mem_range] using hk)]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hd_pos : 0 < 2 * 3 ^ n := by positivity
      have : P.natDegree ≤ 2 * 3 ^ n - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => Nat.le_sub_one_of_lt (hdeg j hj)
      omega
  let φ : ℤ_[3] →+* AlgCl3 := (algebraMap ℚ_[3] AlgCl3).comp (algebraMap ℤ_[3] ℚ_[3])
  have hev := congr_arg (Polynomial.eval₂ φ (zeta3 (n + 1))) hP_eq
  have hev_r : Polynomial.eval₂ φ (zeta3 (n + 1))
      (∑ k ∈ Finset.range (2 * 3 ^ n), Polynomial.C (P.coeff k) * Polynomial.X ^ k) =
      ∑ j ∈ Finset.range (2 * 3 ^ n),
        algebraMap ℚ_[3] AlgCl3 (P.coeff j : ℚ_[3]) * zeta3 (n + 1) ^ j := by
    rw [Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rfl
  have hev_l : Polynomial.eval₂ φ (zeta3 (n + 1)) P =
      ∑ j ∈ Finset.range (2 * 3 ^ n), algebraMap ℚ_[3] AlgCl3 (c j) * pi3 n ^ j := by
    rw [Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < 2 * 3 ^ n := Finset.mem_range.mp hj
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one]
    have hd_j : d j = ⟨c j, hc j hjlt⟩ := dif_pos hjlt
    rw [hd_j]
    simp only [φ, RingHom.coe_comp, pi3]
    rfl
  rw [← hev_r, ← hev, hev_l]

/-- Normalized cyclotomic trace `R_{N+1, m+1}(a)` for `m ≤ N`, equal to the average over
`Gal(K_{N+1} / K_{m+1})` (sending `ζ_{N+1}^j ↦ ζ_{m+1}^q` if `j = 3^{N-m} * q`, else `0`). -/
lemma trace_zeta3_pow {m N : ℕ} (hm : m ≤ N) (j : ℕ) :
    ((3 ^ (N - m) : ℕ) : AlgCl3)⁻¹ *
      (∑ r ∈ Finset.range (3 ^ (N - m)),
        (zeta3 (N + 1) * zeta3 (N - m) ^ r) ^ j) =
      if 3 ^ (N - m) ∣ j then zeta3 (m + 1) ^ (j / 3 ^ (N - m)) else 0 := by
  set d := N - m
  have hsum_eq : ∑ r ∈ Finset.range (3 ^ d), (zeta3 (N + 1) * zeta3 d ^ r) ^ j =
      zeta3 (N + 1) ^ j * ∑ r ∈ Finset.range (3 ^ d), (zeta3 d ^ j) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm r j, pow_mul]
  rw [hsum_eq]
  have hprim := isPrimitiveRoot_zeta3 d
  by_cases hdvd : 3 ^ d ∣ j
  · rw [if_pos hdvd]
    obtain ⟨q, hq⟩ := hdvd
    have h1 : zeta3 d ^ j = 1 := by rw [hq, pow_mul, hprim.pow_eq_one, one_pow]
    have h2 : zeta3 (N + 1) ^ j = zeta3 (m + 1) ^ q := by
      rw [hq, pow_mul]
      have : zeta3 (N + 1) ^ (3 ^ d) = zeta3 (m + 1) := by
        simpa [d, show N + 1 - (m + 1) = N - m by omega] using
          zeta3_pow_sub (show m + 1 ≤ N + 1 by omega)
      rw [this]
    have hd_pos : 0 < 3 ^ d := by positivity
    have hne : ((3 ^ d : ℕ) : AlgCl3) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hqdiv : j / 3 ^ d = q := by rw [hq, Nat.mul_div_cancel_left q hd_pos]
    rw [hqdiv, h2]
    simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [mul_comm (zeta3 (m + 1) ^ q), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · rw [if_neg hdvd]
    have hne1 : zeta3 d ^ j ≠ 1 := fun h => hdvd (hprim.dvd_of_pow_eq_one j h)
    have hgeom : ∑ r ∈ Finset.range (3 ^ d), (zeta3 d ^ j) ^ r = 0 := by
      have := geom_sum_mul (zeta3 d ^ j) (3 ^ d)
      rw [← pow_mul, mul_comm j, pow_mul, hprim.pow_eq_one, one_pow, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne1)
    rw [hgeom, mul_zero, mul_zero]

/-- Galois conjugation in `Gal(K_{N+1} / ℚ_3)` sending `ζ_{N+1} ↦ ζ_{N+1}^u` for `3 ∤ u`. -/
lemma aeval_phi3Poly_pow (n u : ℕ) (hu : ¬ 3 ∣ u) :
    Polynomial.aeval (zeta3 (n + 1) ^ u) (phi3Poly n) = 0 := by
  have h1 : (zeta3 (n + 1) ^ u) ^ (3 ^ n) = zeta3 1 ^ u := by
    rw [← pow_mul, mul_comm u, pow_mul]
    have : zeta3 (n + 1) ^ (3 ^ n) = zeta3 1 := by simpa [add_comm] using zeta3_pow_add 1 n
    rw [this]
  have hcube : (zeta3 1 ^ u) ^ 3 - 1 = 0 := by
    rw [← pow_mul, mul_comm u, pow_mul, zeta3_one_prim.pow_eq_one, one_pow, sub_self]
  have hne : zeta3 1 ^ u - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h => hu (zeta3_one_prim.dvd_of_pow_eq_one u h)
  have hfac : (zeta3 1 ^ u) ^ 3 - 1 =
      (zeta3 1 ^ u - 1) * ((zeta3 1 ^ u) ^ 2 + zeta3 1 ^ u + 1) := by ring
  have hsum : (zeta3 1 ^ u) ^ 2 + zeta3 1 ^ u + 1 = 0 :=
    (mul_eq_zero.mp (hfac ▸ hcube)).resolve_left hne
  simp only [phi3Poly, map_add, map_pow, map_one, Polynomial.aeval_X]
  rw [show 2 * 3 ^ n = 3 ^ n * 2 by ring, pow_mul, h1, hsum]

lemma algHom_Kcyc_ext {n : ℕ} {φ₁ φ₂ : Kcyc n →ₐ[ℚ_[3]] AlgCl3}
    (h : φ₁ ⟨zeta3 n, IntermediateField.mem_adjoin_simple_self _ _⟩ =
      φ₂ ⟨zeta3 n, IntermediateField.mem_adjoin_simple_self _ _⟩) : φ₁ = φ₂ := by
  let pb := IntermediateField.adjoin.powerBasis (isIntegral_zeta3 n)
  exact pb.algHom_ext h

lemma minpoly_adjoin_gen {F : Type*} [Field F] [Algebra F AlgCl3] {z : AlgCl3}
    (hz : IsIntegral F z) :
    minpoly F (IntermediateField.adjoin.powerBasis hz).gen = minpoly F z :=
  (minpoly.algebraMap_eq
    (algebraMap (IntermediateField.adjoin F ({z} : Set AlgCl3)) AlgCl3).injective
    (IntermediateField.adjoin.powerBasis hz).gen).symm

noncomputable def cycConjHom (n u : ℕ) (hu : ¬ 3 ∣ u) : Kcyc (n + 1) →ₐ[ℚ_[3]] AlgCl3 :=
  (IntermediateField.adjoin.powerBasis (isIntegral_zeta3 (n + 1))).lift
    (zeta3 (n + 1) ^ u) (by
      rw [minpoly_adjoin_gen (isIntegral_zeta3 (n + 1)), minpoly_zeta3_succ, aeval_map_intCast]
      exact aeval_phi3Poly_pow n u hu)

lemma cycConjHom_zeta3 (n u : ℕ) (hu : ¬ 3 ∣ u) :
    cycConjHom n u hu ⟨zeta3 (n + 1), IntermediateField.mem_adjoin_simple_self _ _⟩ =
      zeta3 (n + 1) ^ u :=
  (IntermediateField.adjoin.powerBasis (isIntegral_zeta3 (n + 1))).lift_gen _ _

lemma cycConjHom_zeta3_le {m n : ℕ} (hm : m ≤ n + 1) (u : ℕ) (hu : ¬ 3 ∣ u) :
    cycConjHom n u hu ⟨zeta3 m, Kcyc_mono hm (IntermediateField.mem_adjoin_simple_self _ _)⟩ =
      zeta3 m ^ u := by
  have hsub : (⟨zeta3 m, Kcyc_mono hm (IntermediateField.mem_adjoin_simple_self _ _)⟩ :
      Kcyc (n + 1)) =
      ⟨zeta3 (n + 1), IntermediateField.mem_adjoin_simple_self _ _⟩ ^ (3 ^ (n + 1 - m)) := by
    ext; exact (zeta3_pow_sub hm).symm
  rw [hsub, map_pow, cycConjHom_zeta3, ← pow_mul, mul_comm u, pow_mul, zeta3_pow_sub hm]

lemma cycConjHom_mem {n u : ℕ} (hu : ¬ 3 ∣ u) (x : Kcyc (n + 1)) :
    cycConjHom n u hu x ∈ Kcyc (n + 1) := by
  let pb : PowerBasis ℚ_[3] (Kcyc (n + 1)) :=
    IntermediateField.adjoin.powerBasis (isIntegral_zeta3 (n + 1))
  have hx : x = ∑ i : Fin pb.dim, pb.basis.repr x i • pb.basis i := (pb.basis.sum_repr x).symm
  rw [hx, map_sum]
  refine sum_mem fun i _ => ?_
  rw [AlgHom.map_smul_of_tower, PowerBasis.coe_basis, map_pow, Algebra.smul_def,
    show cycConjHom n u hu pb.gen = zeta3 (n + 1) ^ u from cycConjHom_zeta3 n u hu]
  exact mul_mem ((Kcyc (n + 1)).algebraMap_mem _)
    (pow_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) u) _)

lemma not_three_dvd_one_add_mul (m r : ℕ) : ¬ 3 ∣ (1 + r * 3 ^ (m + 1)) := by
  intro hdvd
  have h2 : 3 ∣ r * 3 ^ (m + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) r
  have h1 : 3 ∣ 1 := (Nat.dvd_add_iff_left h2).mpr hdvd
  omega

/-- Tate's normalized trace `tateTraceStep m N : Kcyc (N + 1) → AlgCl3` (into `Kcyc (m + 1)`). -/
noncomputable def tateTraceStep (m N : ℕ) (x : Kcyc (N + 1)) : AlgCl3 :=
  ((3 ^ (N - m) : ℕ) : AlgCl3)⁻¹ *
    ∑ r ∈ Finset.range (3 ^ (N - m)),
      cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r) x

lemma zeta3_pow_one_add_mul {m N : ℕ} (hm : m ≤ N) (r : ℕ) :
    zeta3 (N + 1) ^ (1 + r * 3 ^ (m + 1)) = zeta3 (N + 1) * zeta3 (N - m) ^ r := by
  rw [pow_add, pow_one, mul_comm r, pow_mul]
  congr 1
  have : zeta3 (N + 1) ^ (3 ^ (m + 1)) = zeta3 (N - m) := by
    have hs := zeta3_pow_sub (show N - m ≤ N + 1 by omega)
    simpa [show N + 1 - (N - m) = m + 1 by omega] using hs
  rw [this]

lemma tateTraceStep_self {m N : ℕ} (hm : m ≤ N) {a : AlgCl3} (ha : a ∈ Kcyc (m + 1)) :
    tateTraceStep m N ⟨a, Kcyc_mono (by omega) ha⟩ = a := by
  have hfix : ∀ r : ℕ,
      cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r)
        ⟨a, Kcyc_mono (by omega) ha⟩ = a := by
    intro r
    let φ₁ : Kcyc (m + 1) →ₐ[ℚ_[3]] AlgCl3 :=
      (cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r)).comp
        (IntermediateField.inclusion (Kcyc_mono (show m + 1 ≤ N + 1 by omega)))
    let φ₂ : Kcyc (m + 1) →ₐ[ℚ_[3]] AlgCl3 := (Kcyc (m + 1)).val
    have heq : φ₁ = φ₂ := algHom_Kcyc_ext (by
      show cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r)
          ⟨zeta3 (m + 1), _⟩ = zeta3 (m + 1)
      rw [cycConjHom_zeta3_le (by omega), pow_add, pow_one, mul_comm r, pow_mul,
        zeta3_pow_eq_one, one_pow, mul_one])
    exact congr_arg (fun f : Kcyc (m + 1) →ₐ[ℚ_[3]] AlgCl3 => f ⟨a, ha⟩) heq
  unfold tateTraceStep
  simp only [hfix, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne : ((3 ^ (N - m) : ℕ) : AlgCl3) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

lemma tateTraceStep_add (m N : ℕ) (x y : Kcyc (N + 1)) :
    tateTraceStep m N (x + y) = tateTraceStep m N x + tateTraceStep m N y := by
  simp only [tateTraceStep, map_add, Finset.sum_add_distrib, mul_add]

lemma tateTraceStep_smul (m N : ℕ) (q : ℚ_[3]) (x : Kcyc (N + 1)) :
    tateTraceStep m N (q • x) = algebraMap ℚ_[3] AlgCl3 q * tateTraceStep m N x := by
  unfold tateTraceStep
  have h : ∀ r : ℕ,
      cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r) (q • x) =
        algebraMap ℚ_[3] AlgCl3 q *
          cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r) x := fun r => by
    rw [AlgHom.map_smul_of_tower, Algebra.smul_def]
  simp only [h, ← Finset.mul_sum]
  ring

lemma tateTraceStep_sum_zeta3 {m N : ℕ} (hm : m ≤ N) (b : ℕ → ℤ_[3]) {x : Kcyc (N + 1)}
    (hb : (x : AlgCl3) = ∑ j ∈ Finset.range (2 * 3 ^ N),
      algebraMap ℚ_[3] AlgCl3 (b j : ℚ_[3]) * zeta3 (N + 1) ^ j) :
    tateTraceStep m N x = ∑ j ∈ Finset.range (2 * 3 ^ N),
      algebraMap ℚ_[3] AlgCl3 (b j : ℚ_[3]) *
        (if 3 ^ (N - m) ∣ j then zeta3 (m + 1) ^ (j / 3 ^ (N - m)) else 0) := by
  let zN : Kcyc (N + 1) := ⟨zeta3 (N + 1), IntermediateField.mem_adjoin_simple_self _ _⟩
  have hx_eq : x = ∑ j ∈ Finset.range (2 * 3 ^ N), (b j : ℚ_[3]) • (zN ^ j) := by
    ext
    rw [hb, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [SetLike.val_smul, Algebra.smul_def]; rfl
  rw [hx_eq]
  unfold tateTraceStep
  have hterm : ∀ r : ℕ,
      cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r)
        (∑ j ∈ Finset.range (2 * 3 ^ N), (b j : ℚ_[3]) • (zN ^ j)) =
      ∑ j ∈ Finset.range (2 * 3 ^ N),
        algebraMap ℚ_[3] AlgCl3 (b j : ℚ_[3]) *
          (zeta3 (N + 1) * zeta3 (N - m) ^ r) ^ j := fun r => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AlgHom.map_smul_of_tower, Algebra.smul_def, map_pow, cycConjHom_zeta3,
      zeta3_pow_one_add_mul hm]
  simp only [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← trace_zeta3_pow hm j, ← Finset.mul_sum]
  ring

lemma tateTraceStep_mem {m N : ℕ} (hm : m ≤ N) (x : Kcyc (N + 1)) :
    tateTraceStep m N x ∈ Kcyc (m + 1) := by
  by_cases hx : x = 0
  · subst hx; simp [tateTraceStep]
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, ‖((3 : ℚ_[3]) ^ k)‖ * ‖(x : AlgCl3)‖ ≤ 1 := by
      obtain ⟨t, ht⟩ := exists_nat_gt ‖(x : AlgCl3)‖
      refine ⟨(t : ℤ), ?_⟩
      have h3t : ‖((3 : ℚ_[3]) ^ (t : ℤ))‖ = ((3 : ℝ) ^ t)⁻¹ := by
        have hp := Padic.norm_p_zpow (p := 3) (t : ℤ)
        rw [zpow_neg, zpow_natCast] at hp
        exact_mod_cast hp
      rw [h3t, inv_mul_le_iff₀ (by positivity)]
      have hbt : (t : ℝ) ≤ (3 : ℝ) ^ t := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3) (n := t)).le
      linarith
    set q : ℚ_[3] := (3 : ℚ_[3]) ^ k
    have hq_ne : q ≠ 0 := zpow_ne_zero k (by norm_num)
    let y : Kcyc (N + 1) := q • x
    have hy_norm : ‖(y : AlgCl3)‖ ≤ 1 := by
      have hy_val : (y : AlgCl3) = algebraMap ℚ_[3] AlgCl3 q * (x : AlgCl3) := by
        rw [SetLike.val_smul, Algebra.smul_def]
      rwa [hy_val, norm_mul, norm_algMap_eq]
    obtain ⟨b, hb⟩ := int_Kcyc_eq_sum_zeta3 N y.2 hy_norm
    have htr_y := tateTraceStep_sum_zeta3 hm b hb
    have hy_mem : tateTraceStep m N y ∈ Kcyc (m + 1) := by
      rw [htr_y]
      refine sum_mem fun j _ => mul_mem ((Kcyc (m + 1)).algebraMap_mem _) ?_
      split_ifs
      · exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _
      · exact zero_mem _
    have hx_eq : x = q⁻¹ • y := by simp [y, inv_smul_smul₀ hq_ne]
    rw [hx_eq, tateTraceStep_smul]
    exact mul_mem ((Kcyc (m + 1)).algebraMap_mem _) hy_mem

lemma tateTraceStep_norm_le_one_of_le_one {m N : ℕ} (hm : m ≤ N) (x : Kcyc (N + 1))
    (hx : ‖(x : AlgCl3)‖ ≤ 1) : ‖tateTraceStep m N x‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := int_Kcyc_eq_sum_zeta3 N x.2 hx
  rw [tateTraceStep_sum_zeta3 hm b hb]
  refine norm_finset_sum_le_alg _ _ zero_le_one fun j _ => ?_
  rw [norm_mul, norm_algMap_eq]
  refine mul_le_one₀ (PadicInt.norm_le_one (b j)) (norm_nonneg _) ?_
  split_ifs
  · rw [norm_pow, norm_zeta3, one_pow]
  · simp

/-- Operator norm bound `‖R_{N+1, m+1}(x)‖ ≤ 3 * ‖x‖` for all `x ∈ K_{N+1}` and `m ≤ N`. -/
lemma tateTraceStep_norm_le {m N : ℕ} (hm : m ≤ N) (x : Kcyc (N + 1)) :
    ‖tateTraceStep m N x‖ ≤ 3 * ‖(x : AlgCl3)‖ := by
  by_cases hx : (x : AlgCl3) = 0
  · have hx0 : x = 0 := Subtype.ext hx
    simp [hx0, tateTraceStep]
  · have hpos : 0 < ‖(x : AlgCl3)‖ := norm_pos_iff.mpr hx
    set k : ℤ := ⌈Real.log ‖(x : AlgCl3)‖ / Real.log 3⌉
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hk_ge : Real.log ‖(x : AlgCl3)‖ / Real.log 3 ≤ k := Int.le_ceil _
    have hk_lt : (k : ℝ) - 1 < Real.log ‖(x : AlgCl3)‖ / Real.log 3 := by
      have := Int.ceil_lt_add_one (Real.log ‖(x : AlgCl3)‖ / Real.log 3); linarith
    have hx_le : ‖(x : AlgCl3)‖ ≤ (3 : ℝ) ^ k := by
      rw [← Real.rpow_intCast, ← Real.log_le_log_iff hpos (Real.rpow_pos_of_pos (by norm_num) _),
        Real.log_rpow (by norm_num)]
      exact (div_le_iff₀ hlog3).mp hk_ge
    have hx_gt : (3 : ℝ) ^ (k - 1) < ‖(x : AlgCl3)‖ := by
      rw [← Real.rpow_intCast, ← Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) _) hpos,
        Real.log_rpow (by norm_num), Int.cast_sub, Int.cast_one]
      exact (lt_div_iff₀ hlog3).mp hk_lt
    set q : ℚ_[3] := (3 : ℚ_[3]) ^ k
    have hq_norm : ‖q‖ = (3 : ℝ) ^ (-k) := Padic.norm_p_zpow k
    have hqx : ‖((q • x : Kcyc (N + 1)) : AlgCl3)‖ ≤ 1 := by
      have hqv : ((q • x : Kcyc (N + 1)) : AlgCl3) = algebraMap ℚ_[3] AlgCl3 q * (x : AlgCl3) := by
        rw [SetLike.val_smul, Algebra.smul_def]
      rw [hqv, norm_mul, norm_algMap_eq, hq_norm, zpow_neg]
      exact inv_mul_le_one_of_le₀ hx_le (by positivity)
    have htr := tateTraceStep_norm_le_one_of_le_one hm (q • x) hqx
    rw [tateTraceStep_smul, norm_mul, norm_algMap_eq,
      hq_norm, zpow_neg] at htr
    have h1 : ‖tateTraceStep m N x‖ ≤ (3 : ℝ) ^ k := by
      have hp : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos (by norm_num) k
      calc ‖tateTraceStep m N x‖ = (3 : ℝ) ^ k * (((3 : ℝ) ^ k)⁻¹ * ‖tateTraceStep m N x‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
        _ ≤ (3 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left htr hp.le
        _ = (3 : ℝ) ^ k := mul_one _
    have h2 : (3 : ℝ) ^ k < 3 * ‖(x : AlgCl3)‖ := by
      have : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
        rw [zpow_sub₀ (by norm_num), zpow_one]; ring
      linarith
    exact h1.trans h2.le

lemma tateTraceStep_compat {m N₁ N₂ : ℕ} (hm : m ≤ N₁) (hN : N₁ ≤ N₂) (x : Kcyc (N₁ + 1)) :
    tateTraceStep m N₂ ⟨(x : AlgCl3), Kcyc_mono (by omega) x.2⟩ = tateTraceStep m N₁ x := by
  unfold tateTraceStep
  have hsplit : 3 ^ (N₂ - m) = 3 ^ (N₁ - m) * 3 ^ (N₂ - N₁) := by
    rw [← pow_add]; congr 1; omega
  have hval : ∀ (a b : ℕ),
      cycConjHom N₂ (1 + (a + b * 3 ^ (N₁ - m)) * 3 ^ (m + 1))
        (not_three_dvd_one_add_mul m _) ⟨(x : AlgCl3), Kcyc_mono (by omega) x.2⟩ =
      cycConjHom N₁ (1 + a * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m a) x := by
    intro a b
    let φ₁ : Kcyc (N₁ + 1) →ₐ[ℚ_[3]] AlgCl3 :=
      (cycConjHom N₂ (1 + (a + b * 3 ^ (N₁ - m)) * 3 ^ (m + 1))
        (not_three_dvd_one_add_mul m _)).comp
        (IntermediateField.inclusion (Kcyc_mono (show N₁ + 1 ≤ N₂ + 1 by omega)))
    let φ₂ : Kcyc (N₁ + 1) →ₐ[ℚ_[3]] AlgCl3 :=
      cycConjHom N₁ (1 + a * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m a)
    have heq : φ₁ = φ₂ := algHom_Kcyc_ext (by
      show cycConjHom N₂ (1 + (a + b * 3 ^ (N₁ - m)) * 3 ^ (m + 1))
          (not_three_dvd_one_add_mul m _) ⟨zeta3 (N₁ + 1), _⟩ =
        cycConjHom N₁ (1 + a * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m a) ⟨zeta3 (N₁ + 1), _⟩
      rw [cycConjHom_zeta3_le (by omega), cycConjHom_zeta3]
      have hexp : 1 + (a + b * 3 ^ (N₁ - m)) * 3 ^ (m + 1) =
          (1 + a * 3 ^ (m + 1)) + b * 3 ^ (N₁ + 1) := by
        have : 3 ^ (N₁ - m) * 3 ^ (m + 1) = 3 ^ (N₁ + 1) := by
          rw [← pow_add]; congr 1; omega
        calc 1 + (a + b * 3 ^ (N₁ - m)) * 3 ^ (m + 1)
            = 1 + a * 3 ^ (m + 1) + b * (3 ^ (N₁ - m) * 3 ^ (m + 1)) := by ring
          _ = 1 + a * 3 ^ (m + 1) + b * 3 ^ (N₁ + 1) := by rw [this]
      rw [hexp, pow_add, mul_comm b, pow_mul, zeta3_pow_eq_one, one_pow, mul_one])
    exact congr_arg (fun f : Kcyc (N₁ + 1) →ₐ[ℚ_[3]] AlgCl3 => f x) heq
  have hsum : ∑ r ∈ Finset.range (3 ^ (N₂ - m)),
      cycConjHom N₂ (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r)
        ⟨(x : AlgCl3), Kcyc_mono (by omega) x.2⟩ =
      ((3 ^ (N₂ - N₁) : ℕ) : AlgCl3) *
        ∑ a ∈ Finset.range (3 ^ (N₁ - m)),
          cycConjHom N₁ (1 + a * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m a) x := by
    have hd1 : 0 < 3 ^ (N₁ - m) := by positivity
    rw [hsplit]
    have hbij : ∑ r ∈ Finset.range (3 ^ (N₁ - m) * 3 ^ (N₂ - N₁)),
        cycConjHom N₂ (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r)
          ⟨(x : AlgCl3), Kcyc_mono (by omega) x.2⟩ =
        ∑ p ∈ Finset.range (3 ^ (N₁ - m)) ×ˢ Finset.range (3 ^ (N₂ - N₁)),
          cycConjHom N₂ (1 + (p.1 + p.2 * 3 ^ (N₁ - m)) * 3 ^ (m + 1))
            (not_three_dvd_one_add_mul m _)
            ⟨(x : AlgCl3), Kcyc_mono (by omega) x.2⟩ := by
      refine Finset.sum_bij (fun r _ => (r % 3 ^ (N₁ - m), r / 3 ^ (N₁ - m))) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hd1),
          Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hr)⟩
      · intro r₁ _ r₂ _ h
        rw [Prod.mk.injEq] at h
        rw [← Nat.mod_add_div r₁ (3 ^ (N₁ - m)), ← Nat.mod_add_div r₂ (3 ^ (N₁ - m)),
          h.1, h.2]
      · rintro ⟨a, b⟩ hp
        rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
        rw [Finset.mem_range] at ha hb
        refine ⟨a + b * 3 ^ (N₁ - m), Finset.mem_range.mpr (by nlinarith), ?_⟩
        ext
        · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
        · simp [Nat.add_mul_div_right _ _ hd1, Nat.div_eq_of_lt ha]
      · intro r _
        have hr_eq : r % 3 ^ (N₁ - m) + r / 3 ^ (N₁ - m) * 3 ^ (N₁ - m) = r := by
          rw [mul_comm]; exact Nat.mod_add_div r _
        simp only [hr_eq]
    rw [hbij, Finset.sum_product]
    simp only [hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have hne2 : ((3 ^ (N₂ - N₁) : ℕ) : AlgCl3) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [hsum, hsplit, Nat.cast_mul, mul_inv_rev, ← mul_assoc]
  congr 1
  rw [mul_right_comm, inv_mul_cancel₀ hne2, one_mul]

lemma gal_mem_Kcyc (g : G3) (N : ℕ) (x : Kcyc (N + 1)) : g x ∈ Kcyc (N + 1) := by
  obtain ⟨c, hc⟩ := (mem_Kcyc_succ_iff N x).mp x.2
  have hpow1 : g (zeta3 (N + 1)) ^ (3 ^ (N + 1)) = 1 := by
    rw [← map_pow, zeta3_pow_eq_one, map_one]
  obtain ⟨k, _, hgk⟩ := (isPrimitiveRoot_zeta3 (N + 1)).eq_pow_of_pow_eq_one hpow1
  have hgpi : g (pi3 N) ∈ Kcyc (N + 1) := by
    rw [pi3, map_sub, ← hgk, map_one]
    exact sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) k) (one_mem _)
  rw [hc, map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_mul, algEquiv_Qp_of_gal, map_pow]
  exact mul_mem ((Kcyc (N + 1)).algebraMap_mem _) (pow_mem hgpi j)

noncomputable def galRestrictKcyc (g : G3) (N : ℕ) : Kcyc (N + 1) →ₐ[ℚ_[3]] Kcyc (N + 1) where
  toFun y := ⟨g y, gal_mem_Kcyc g N y⟩
  map_one' := Subtype.ext (map_one g)
  map_mul' y₁ y₂ := Subtype.ext (map_mul g (y₁ : AlgCl3) (y₂ : AlgCl3))
  map_zero' := Subtype.ext (map_zero g)
  map_add' y₁ y₂ := Subtype.ext (map_add g (y₁ : AlgCl3) (y₂ : AlgCl3))
  commutes' q := Subtype.ext (algEquiv_Qp_of_gal g q)

lemma cycConjHom_comp_gal {m N : ℕ} (hm : m ≤ N) (g : G3) (r s : ℕ)
    (hgz : g (zeta3 (N + 1)) = zeta3 (N + 1) ^ (1 + s * 3 ^ (m + 1))) (x : Kcyc (N + 1)) :
    cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r)
      (galRestrictKcyc g N x) =
    cycConjHom N (1 + ((r + s + r * s * 3 ^ (m + 1)) % (3 ^ (N - m))) * 3 ^ (m + 1))
      (not_three_dvd_one_add_mul m _) x := by
  set d := 3 ^ (N - m)
  set t := r + s + r * s * 3 ^ (m + 1)
  let ψ₁ : Kcyc (N + 1) →ₐ[ℚ_[3]] AlgCl3 :=
    (cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r)).comp
      (galRestrictKcyc g N)
  have hψ : ψ₁ = cycConjHom N (1 + (t % d) * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m _) :=
    algHom_Kcyc_ext (by
      let zN : Kcyc (N + 1) := ⟨zeta3 (N + 1), IntermediateField.mem_adjoin_simple_self _ _⟩
      have hgz' : galRestrictKcyc g N zN = zN ^ (1 + s * 3 ^ (m + 1)) := Subtype.ext hgz
      change cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r)
        (galRestrictKcyc g N zN) =
        cycConjHom N (1 + (t % d) * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m _) zN
      rw [hgz', map_pow, cycConjHom_zeta3, cycConjHom_zeta3, ← pow_mul]
      have hprod : (1 + r * 3 ^ (m + 1)) * (1 + s * 3 ^ (m + 1)) = 1 + t * 3 ^ (m + 1) := by ring
      have hdiv : t = t % d + d * (t / d) := (Nat.mod_add_div t d).symm
      have hdm : d * 3 ^ (m + 1) = 3 ^ (N + 1) := by
        simp only [d, ← pow_add]; congr 1; omega
      have hexp : 1 + t * 3 ^ (m + 1) =
          (1 + (t % d) * 3 ^ (m + 1)) + (t / d) * 3 ^ (N + 1) := by
        rw [← hdm]
        calc 1 + t * 3 ^ (m + 1)
            = 1 + (t % d + d * (t / d)) * 3 ^ (m + 1) := by rw [← hdiv]
          _ = 1 + (t % d) * 3 ^ (m + 1) + (t / d) * (d * 3 ^ (m + 1)) := by ring
      have h1 : zeta3 (N + 1) ^ (1 + t * 3 ^ (m + 1)) =
          zeta3 (N + 1) ^ (1 + (t % d) * 3 ^ (m + 1)) := by
        rw [hexp, pow_add, mul_comm (t / d), pow_mul, zeta3_pow_eq_one, one_pow, mul_one]
      rw [hprod, h1])
  exact congr_arg (fun f : Kcyc (N + 1) →ₐ[ℚ_[3]] AlgCl3 => f x) hψ

lemma tateTraceStep_gal_inv {m N : ℕ} (hm : m ≤ N) (g : G3)
    (hg : ∀ z ∈ Kcyc (m + 1), g z = z) (x : Kcyc (N + 1)) :
    tateTraceStep m N ⟨g x, gal_mem_Kcyc g N x⟩ = tateTraceStep m N x := by
  have hgfix : g (zeta3 (m + 1)) = zeta3 (m + 1) :=
    hg _ (IntermediateField.mem_adjoin_simple_self _ _)
  have hzm_ne : zeta3 (m + 1) ≠ 0 := by
    intro h0; have := norm_zeta3 (m + 1); rw [h0, norm_zero] at this; norm_num at this
  have hzN_ne : zeta3 (N + 1) ≠ 0 := by
    intro h0; have := norm_zeta3 (N + 1); rw [h0, norm_zero] at this; norm_num at this
  have hpow : (g (zeta3 (N + 1)) * (zeta3 (N + 1))⁻¹) ^ (3 ^ (N - m)) = 1 := by
    rw [mul_pow, inv_pow, ← map_pow]
    have hz : zeta3 (N + 1) ^ (3 ^ (N - m)) = zeta3 (m + 1) := by
      simpa [show N + 1 - (m + 1) = N - m by omega] using
        zeta3_pow_sub (show m + 1 ≤ N + 1 by omega)
    rw [hz, hgfix, mul_inv_cancel₀ hzm_ne]
  obtain ⟨s, _, hgs⟩ := (isPrimitiveRoot_zeta3 (N - m)).eq_pow_of_pow_eq_one hpow
  have hgz : g (zeta3 (N + 1)) = zeta3 (N + 1) ^ (1 + s * 3 ^ (m + 1)) := by
    rw [zeta3_pow_one_add_mul hm s, hgs, mul_comm (zeta3 (N + 1)), inv_mul_cancel_right₀ hzN_ne]
  set d := 3 ^ (N - m)
  have hd_pos : 0 < d := by positivity
  have hcomp : ∀ r : ℕ,
      cycConjHom N (1 + r * 3 ^ (m + 1)) (not_three_dvd_one_add_mul m r)
        ⟨g x, gal_mem_Kcyc g N x⟩ =
      cycConjHom N (1 + ((r + s + r * s * 3 ^ (m + 1)) % d) * 3 ^ (m + 1))
        (not_three_dvd_one_add_mul m _) x :=
    fun r => cycConjHom_comp_gal hm g r s hgz x
  unfold tateTraceStep
  congr 1
  simp only [hcomp]
  have hunit : Nat.Coprime (1 + s * 3 ^ (m + 1)) d := by
    refine Nat.Coprime.pow_right (N - m) ?_
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    exact not_three_dvd_one_add_mul m s
  refine Finset.sum_bij (fun r _ => (r + s + r * s * 3 ^ (m + 1)) % d) ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd_pos)
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_range] at hr₁ hr₂
    have hmeq : r₁ * (1 + s * 3 ^ (m + 1)) + s ≡ r₂ * (1 + s * 3 ^ (m + 1)) + s [MOD d] := by
      change _ % d = _ % d
      simpa [show ∀ r, r * (1 + s * 3 ^ (m + 1)) + s = r + s + r * s * 3 ^ (m + 1) by
        intro r; ring] using heq
    have hmul := Nat.ModEq.add_right_cancel' s hmeq
    have hr_eq := Nat.ModEq.cancel_right_of_coprime hunit.symm hmul
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hr_eq
  · intro y hy
    have hinj : Function.Injective (fun r : Fin d =>
        (⟨(r.1 + s + r.1 * s * 3 ^ (m + 1)) % d, Nat.mod_lt _ hd_pos⟩ : Fin d)) := by
      intro r₁ r₂ heq
      have heq' : (r₁.1 + s + r₁.1 * s * 3 ^ (m + 1)) % d =
          (r₂.1 + s + r₂.1 * s * 3 ^ (m + 1)) % d := congr_arg Fin.val heq
      have hmeq : r₁.1 * (1 + s * 3 ^ (m + 1)) + s ≡
          r₂.1 * (1 + s * 3 ^ (m + 1)) + s [MOD d] := by
        change _ % d = _ % d
        simpa [show ∀ r, r * (1 + s * 3 ^ (m + 1)) + s = r + s + r * s * 3 ^ (m + 1) by
          intro r; ring] using heq'
      have hr_eq := Nat.ModEq.cancel_right_of_coprime hunit.symm
        (Nat.ModEq.add_right_cancel' s hmeq)
      ext
      rwa [Nat.ModEq, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hr_eq
    obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨y, Finset.mem_range.mp hy⟩
    exact ⟨r.1, Finset.mem_range.mpr r.2, congr_arg Fin.val hr⟩

/-! ### Part 2A: Ax's Lemma (`ℂ_3^{H_{ℚ_3}} = K̂_∞`) via Lucas + Hasse derivatives -/

lemma not_three_dvd_choose_pred_pow (t m : ℕ) (hm : m < 3 ^ t) :
    ¬ 3 ∣ Nat.choose (3 ^ t - 1) m := by
  induction t generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this; norm_num
  | succ t ih =>
    have hpos : 0 < 3 ^ t := by positivity
    have hmod : (3 ^ (t + 1) - 1) % 3 = 2 := by rw [pow_succ]; omega
    have hdiv : (3 ^ (t + 1) - 1) / 3 = 3 ^ t - 1 := by rw [pow_succ]; omega
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 3 ^ (t + 1) - 1) (k := m) (p := 3)
    rw [hmod, hdiv] at hluc
    intro hdvd
    have h0 : (2).choose (m % 3) * (3 ^ t - 1).choose (m / 3) % 3 = 0 := by
      rw [← hluc]; exact Nat.mod_eq_zero_of_dvd hdvd
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with hm3 | hm3 | hm3 <;>
        rw [hm3] at h1 <;> norm_num at h1
    · exact ih (m / 3) (by rw [pow_succ] at hm; omega) h2

lemma not_three_dvd_choose_pow_lt (t d : ℕ) (h1 : 3 ^ t < d) (h2 : d < 3 ^ (t + 1)) :
    ¬ 3 ∣ Nat.choose d (3 ^ t) := by
  induction t generalizing d with
  | zero =>
    have : d = 2 := by norm_num at h1 h2; omega
    subst this; norm_num
  | succ t ih =>
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := d) (k := 3 ^ (t + 1)) (p := 3)
    have hk0 : 3 ^ (t + 1) % 3 = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
    have hkd : 3 ^ (t + 1) / 3 = 3 ^ t := by rw [pow_succ]; exact Nat.mul_div_left _ (by omega)
    rw [hk0, hkd, Nat.choose_zero_right, one_mul] at hluc
    intro hdvd
    have hdiv_dvd : 3 ∣ (d / 3).choose (3 ^ t) :=
      Nat.dvd_of_mod_eq_zero (by rw [← hluc]; exact Nat.mod_eq_zero_of_dvd hdvd)
    by_cases hlt : 3 ^ t < d / 3
    · exact ih (d / 3) hlt (by rw [pow_succ] at h2; omega) hdiv_dvd
    · have heq : d / 3 = 3 ^ t := by rw [pow_succ] at h1; omega
      rw [heq, Nat.choose_self] at hdiv_dvd; omega

lemma norm_natCast_Qp_of_not_dvd {k : ℕ} (hk : ¬ 3 ∣ k) : ‖(k : ℚ_[3])‖ = 1 := by
  have hle : ‖((k : ℤ) : ℚ_[3])‖ ≤ 1 := PadicInt.norm_le_one (k : ℤ_[3])
  have hge : ¬ ‖((k : ℤ) : ℚ_[3])‖ < 1 := fun hlt =>
    hk (by exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (p := 3) (k : ℤ)).mp hlt)
  exact_mod_cast le_antisymm hle (not_lt.mp hge)

lemma norm_choose_pow_ge (t d : ℕ) (h1 : 3 ^ t < d) (h2 : d ≤ 3 ^ (t + 1)) :
    (3 : ℝ)⁻¹ ≤ ‖((Nat.choose d (3 ^ t) : ℕ) : AlgCl3)‖ := by
  have hnorm_nat : ∀ k : ℕ, ‖((k : ℕ) : AlgCl3)‖ = ‖((k : ℕ) : ℚ_[3])‖ := fun k => by
    rw [show ((k : ℕ) : AlgCl3) = algebraMap ℚ_[3] AlgCl3 (k : ℚ_[3]) from (map_natCast _ k).symm,
      norm_algMap_eq]
  rw [hnorm_nat]
  rcases lt_or_eq_of_le h2 with hlt | rfl
  · rw [norm_natCast_Qp_of_not_dvd (not_three_dvd_choose_pow_lt t d h1 hlt)]; norm_num
  · have hpos : 0 < 3 ^ t := by positivity
    have hpos1 : 0 < 3 ^ (t + 1) := by positivity
    have hid : Nat.choose (3 ^ (t + 1)) (3 ^ t) =
        3 * Nat.choose (3 ^ (t + 1) - 1) (3 ^ t - 1) := by
      have h := Nat.add_one_mul_choose_eq (3 ^ (t + 1) - 1) (3 ^ t - 1)
      rw [Nat.sub_add_cancel hpos1, Nat.sub_add_cancel hpos, pow_succ] at h
      exact Nat.eq_of_mul_eq_mul_left hpos (by
        calc 3 ^ t * (3 ^ (t + 1)).choose (3 ^ t)
            = (3 ^ (t + 1)).choose (3 ^ t) * 3 ^ t := mul_comm _ _
          _ = 3 ^ t * 3 * (3 ^ (t + 1) - 1).choose (3 ^ t - 1) := h.symm
          _ = 3 ^ t * (3 * (3 ^ (t + 1) - 1).choose (3 ^ t - 1)) := mul_assoc _ _ _)
    have hp3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p (p := 3)
    rw [hid, Nat.cast_mul, norm_mul, Nat.cast_ofNat, hp3,
      norm_natCast_Qp_of_not_dvd (not_three_dvd_choose_pred_pow (t + 1) (3 ^ t - 1) (by
        have : 3 ^ t < 3 ^ (t + 1) := by rw [pow_succ]; omega
        omega)), mul_one]

lemma monic_and_deg_prod_sub (l : List AlgCl3) :
    ((l.map fun c => Polynomial.X - Polynomial.C c).prod).Monic ∧
      ((l.map fun c => Polynomial.X - Polynomial.C c).prod).natDegree = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have ha : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    refine ⟨ha.mul ih.1, ?_⟩
    rw [Polynomial.natDegree_mul ha.ne_zero ih.1.ne_zero, Polynomial.natDegree_X_sub_C,
      ih.2, add_comm]

lemma norm_prod_sub_coeff_le (l : List AlgCl3) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hl : ∀ c ∈ l, ‖c‖ ≤ Δ) (r : ℕ) :
    ‖((l.map fun c => Polynomial.X - Polynomial.C c).prod).coeff r‖ ≤
      Δ ^ (l.length - r) := by
  induction l generalizing r with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.zero_sub, pow_zero,
      Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    set Q := (l.map fun c => Polynomial.X - Polynomial.C c).prod
    have ha : ‖a‖ ≤ Δ := hl a List.mem_cons_self
    have hQ : ∀ k, ‖Q.coeff k‖ ≤ Δ ^ (l.length - k) :=
      ih (fun c hc => hl c (List.mem_cons_of_mem a hc))
    have ⟨hmQ, hdegQ⟩ := monic_and_deg_prod_sub l
    by_cases hgt : l.length + 1 < r
    · have hm : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
      have h0 : ((Polynomial.X - Polynomial.C a) * Q).coeff r = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_mul hm.ne_zero hmQ.ne_zero,
            Polynomial.natDegree_X_sub_C, hdegQ]; omega)
      rw [h0, norm_zero]; positivity
    · cases r with
      | zero =>
        simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_C_mul, zero_sub, norm_neg, norm_mul, Nat.sub_zero, pow_succ']
        exact mul_le_mul ha (hQ 0) (norm_nonneg _) hΔ
      | succ r =>
        have hce : ((Polynomial.X - Polynomial.C a) * Q).coeff (r + 1) =
            Q.coeff r - a * Q.coeff (r + 1) := by
          simp [sub_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
        rw [hce, Nat.succ_sub_succ_eq_sub]
        refine (ultrametric_sub_alg _ _).trans (max_le (hQ r) ?_)
        by_cases hrl : l.length < r + 1
        · have h0 : Q.coeff (r + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdegQ]; exact hrl)
          rw [h0, mul_zero, norm_zero]; positivity
        · rw [norm_mul]
          have hexp : Δ * Δ ^ (l.length - (r + 1)) = Δ ^ (l.length - r) := by
            rw [← pow_succ', show l.length - (r + 1) + 1 = l.length - r by omega]
          rw [← hexp]
          exact mul_le_mul ha (hQ (r + 1)) (norm_nonneg _) hΔ

/-- Ax's Lemma (1970): in `PadicAlgCl 3`, any element `x` moved by at most `Δ` under all
`L`-automorphisms lies within distance `9 * Δ` of `L`. -/
lemma ax_lemma_ind (L : IntermediateField ℚ_[3] AlgCl3) :
    ∀ (k : ℕ) (x : AlgCl3),
      (minpoly L x).natDegree ≤ 3 ^ k →
      ∀ {Δ : ℝ}, 0 ≤ Δ →
        (∀ g : Gal3 L, ‖g x - x‖ ≤ Δ) →
        ∃ a ∈ L, ‖x - a‖ ≤ (3 : ℝ) ^ ((3 / 2 : ℝ) * (1 - ((3 : ℝ)⁻¹) ^ k)) * Δ := by
  intro k
  induction k with
  | zero =>
    intro x hdeg Δ hΔ _
    have hxint : IsIntegral L x := Algebra.IsIntegral.isIntegral x
    have hpos : 0 < (minpoly L x).natDegree := minpoly.natDegree_pos hxint
    have hd1 : (minpoly L x).natDegree = 1 := by simp at hdeg; omega
    have hmon : (minpoly L x).Monic := minpoly.monic hxint
    have hP : minpoly L x = Polynomial.X + Polynomial.C ((minpoly L x).coeff 0) := by
      ext j
      cases j with
      | zero => simp
      | succ j =>
        cases j with
        | zero =>
          have : (minpoly L x).coeff 1 = 1 := by rw [← hd1]; exact hmon.leadingCoeff
          simp [this]
        | succ j =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X]
    have hae := minpoly.aeval L x
    rw [hP, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hae
    refine ⟨-((minpoly L x).coeff 0 : AlgCl3), neg_mem ((minpoly L x).coeff 0).2, ?_⟩
    have hx_eq : x - -((minpoly L x).coeff 0 : AlgCl3) = 0 := by
      simpa [sub_neg_eq_add] using hae
    rw [hx_eq, norm_zero]; positivity
  | succ k ih =>
    intro x hdeg Δ hΔ hmove
    set P : Polynomial L := minpoly L x
    set d : ℕ := P.natDegree
    by_cases hle : d ≤ 3 ^ k
    · obtain ⟨a, ha, hxa⟩ := ih x hle hΔ hmove
      refine ⟨a, ha, hxa.trans ?_⟩
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hΔ
      have : ((3 : ℝ)⁻¹) ^ (k + 1) ≤ ((3 : ℝ)⁻¹) ^ k :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
      linarith
    · push Not at hle
      have hxint : IsIntegral L x := Algebra.IsIntegral.isIntegral x
      have hmon : P.Monic := minpoly.monic hxint
      set r : ℕ := d - 3 ^ k
      set Q : Polynomial L := Polynomial.hasseDeriv r P
      let ι : L →+* AlgCl3 := algebraMap L AlgCl3
      have hPmap_mon : (P.map ι).Monic := hmon.map ι
      have hPmap_deg : (P.map ι).natDegree = d := hmon.natDegree_map ι
      have hsplits : (P.map ι).Splits := IsAlgClosed.splits (P.map ι)
      have hPfac : P.map ι = ((P.map ι).roots.map fun c => Polynomial.X - Polynomial.C c).prod := by
        simpa [hPmap_mon.leadingCoeff] using Polynomial.Splits.eq_prod_roots hsplits
      have hroots_move : ∀ c ∈ (P.map ι).roots, ‖x - c‖ ≤ Δ := by
        intro c hc
        have hroot : Polynomial.aeval c P = 0 := by
          have hev : Polynomial.eval c (P.map ι) = 0 :=
            (Polynomial.mem_roots hPmap_mon.ne_zero).mp hc
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        let E0 := IntermediateField.adjoin L ({x} : Set AlgCl3)
        let pb_x : PowerBasis L E0 := IntermediateField.adjoin.powerBasis hxint
        let φ : E0 →ₐ[L] AlgCl3 :=
          pb_x.lift c (by rw [minpoly_adjoin_gen hxint]; exact hroot)
        obtain ⟨g, hg⟩ := extend_algHom_to_Gal3 L E0 φ
        have hgx : g x = c :=
          (hg ⟨x, IntermediateField.mem_adjoin_simple_self L x⟩).trans (pb_x.lift_gen c _)
        rw [← hgx, norm_sub_rev]
        exact hmove g
      have hQeval_norm : ‖Polynomial.aeval x Q‖ ≤ Δ ^ (3 ^ k) := by
        have hshift : (P.map ι).comp (Polynomial.X + Polynomial.C x) =
            (((P.map ι).roots.toList).map fun c => Polynomial.X - Polynomial.C (c - x)).prod := by
          conv_lhs => rw [hPfac]
          have hml : ∀ ms : Multiset AlgCl3,
              ((ms.map fun c => Polynomial.X - Polynomial.C c).prod).comp
                (Polynomial.X + Polynomial.C x) =
              ((ms.toList.map fun c => Polynomial.X - Polynomial.C (c - x)).prod) := by
            intro ms
            refine Multiset.induction_on ms (by simp) fun c cs ihc => ?_
            have htoList : (c ::ₘ cs).toList.Perm (c :: cs.toList) :=
              Multiset.coe_eq_coe.mp (by
                rw [Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList])
            have hprod_eq :
                ((c ::ₘ cs).toList.map fun u => Polynomial.X - Polynomial.C (u - x)).prod =
                (Polynomial.X - Polynomial.C (c - x)) *
                  (cs.toList.map fun u => Polynomial.X - Polynomial.C (u - x)).prod := by
              rw [← List.prod_cons]
              exact (htoList.map fun u => Polynomial.X - Polynomial.C (u - x)).prod_eq
            rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, ihc, hprod_eq]
            congr 1
            simp [Polynomial.X_comp, Polynomial.C_comp, sub_eq_add_neg, add_assoc]
          exact hml (P.map ι).roots
        have hcoeff : ((P.map ι).comp (Polynomial.X + Polynomial.C x)).coeff r =
            Polynomial.aeval x Q := by
          have htay : ∀ R : Polynomial AlgCl3,
              (R.comp (Polynomial.X + Polynomial.C x)).coeff r =
                Polynomial.eval x (Polynomial.hasseDeriv r R) := by
            intro R
            refine Polynomial.induction_on' R (fun R₁ R₂ h₁ h₂ => ?_) (fun m a => ?_)
            · rw [Polynomial.add_comp, Polynomial.coeff_add, h₁, h₂, map_add, Polynomial.eval_add]
            · rw [Polynomial.monomial_comp, Polynomial.hasseDeriv_monomial,
                Polynomial.eval_monomial, add_pow, Polynomial.coeff_C_mul,
                Polynomial.finsetSum_coeff]
              have htm : ∀ b : ℕ,
                  (Polynomial.X ^ b * Polynomial.C x ^ (m - b) *
                    (m.choose b : Polynomial AlgCl3)).coeff r =
                    if r = b then x ^ (m - b) * (m.choose b : AlgCl3) else 0 := fun b => by
                rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
                  mul_comm (Polynomial.X ^ b), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                by_cases hrb : r = b
                · rw [if_pos hrb, if_pos hrb, mul_one]
                · rw [if_neg hrb, if_neg hrb, mul_zero]
              simp only [htm]
              by_cases hrm : r ≤ m
              · rw [Finset.sum_eq_single r (fun b _ hbr => if_neg hbr.symm)
                  (fun hr => absurd (Finset.mem_range.mpr (by omega)) hr), if_pos rfl]
                ring
              · rw [Finset.sum_eq_zero fun b hb => if_neg (by
                  rw [Finset.mem_range] at hb; omega)]
                rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          have hhmap : Polynomial.hasseDeriv r (P.map ι) = (Polynomial.hasseDeriv r P).map ι := by
            ext j
            rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, Polynomial.coeff_map,
              Polynomial.hasseDeriv_coeff, map_mul, map_natCast]
          rw [htay, hhmap, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        have hlen : (P.map ι).roots.toList.length = d := by
          rw [Multiset.length_toList, ← Polynomial.Splits.natDegree_eq_card_roots hsplits,
            hPmap_deg]
        rw [← hcoeff, hshift]
        have hb := norm_prod_sub_coeff_le ((P.map ι).roots.toList.map fun c => c - x) hΔ
          (fun u hu => by
            rcases List.mem_map.mp hu with ⟨c, hc, rfl⟩
            rw [norm_sub_rev]
            exact hroots_move c (Multiset.mem_toList.mp hc)) r
        have hmap_eq : (((P.map ι).roots.toList.map fun c => c - x).map
            fun u => Polynomial.X - Polynomial.C u) =
            ((P.map ι).roots.toList.map fun c => Polynomial.X - Polynomial.C (c - x)) := by
          rw [List.map_map]; rfl
        have hlen_map : ((P.map ι).roots.toList.map fun c => c - x).length = d := by
          rw [List.length_map, hlen]
        rw [hmap_eq, hlen_map, show d - r = 3 ^ k by omega] at hb
        exact hb
      have hQ_lead : Q.coeff (3 ^ k) = (Nat.choose d (3 ^ k) : L) := by
        simp only [Q, Polynomial.hasseDeriv_coeff]
        have hadd : 3 ^ k + r = d := by omega
        have hch : Nat.choose d r = Nat.choose d (3 ^ k) := by
          have hs := Nat.choose_symm_add (a := 3 ^ k) (b := r)
          rw [hadd] at hs
          exact hs.symm
        rw [hadd, show P.coeff d = 1 from hmon.leadingCoeff, mul_one, hch]
      have hQ_deg : Q.natDegree = 3 ^ k := by
        refine le_antisymm ?_ ?_
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
          rw [Polynomial.hasseDeriv_coeff,
            Polynomial.coeff_eq_zero_of_natDegree_lt (show d < n + r by omega), mul_zero]
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [hQ_lead]
          exact Nat.cast_ne_zero.mpr (Nat.choose_pos hle.le).ne'
      have hQ_ne : Q ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hQ_deg
        have : 0 < 3 ^ k := by positivity
        omega
      have hQmap_deg : (Q.map ι).natDegree = 3 ^ k := by
        rw [Polynomial.natDegree_map_eq_of_injective ι.injective, hQ_deg]
      have hQmap_lead : (Q.map ι).leadingCoeff = ((Nat.choose d (3 ^ k) : ℕ) : AlgCl3) := by
        rw [Polynomial.leadingCoeff, hQmap_deg, Polynomial.coeff_map, hQ_lead, map_natCast]
      have hQsplits : (Q.map ι).Splits := IsAlgClosed.splits (Q.map ι)
      have hQfac := Polynomial.Splits.eq_prod_roots hQsplits
      have hQcard : (Q.map ι).roots.card = 3 ^ k := by
        rw [← Polynomial.Splits.natDegree_eq_card_roots hQsplits, hQmap_deg]
      set Δ' : ℝ := (3 : ℝ) ^ (((3 : ℝ)⁻¹) ^ k) * Δ
      have hΔ'_nonneg : 0 ≤ Δ' := by positivity
      have hex_root : ∃ s ∈ (Q.map ι).roots, ‖x - s‖ ≤ Δ' := by
        by_contra hall
        push Not at hall
        have hprod_gt : (Δ') ^ (3 ^ k) <
            ((Q.map ι).roots.map fun s => ‖x - s‖).prod := by
          rw [← hQcard]
          have hne_roots : (Q.map ι).roots ≠ 0 := by
            intro h0; rw [h0, Multiset.card_zero] at hQcard
            have : 0 < 3 ^ k := by positivity
            omega
          clear hQcard
          obtain ⟨s₀, hs₀⟩ := Multiset.exists_mem_of_ne_zero hne_roots
          obtain ⟨tl, htl⟩ := Multiset.exists_cons_of_mem hs₀
          rw [htl]
          simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
          have hs₀_gt : Δ' < ‖x - s₀‖ := hall s₀ (htl ▸ Multiset.mem_cons_self s₀ tl)
          have htl_ge : Δ' ^ tl.card ≤ (tl.map fun s => ‖x - s‖).prod := by
            have hall_tl : ∀ s ∈ tl, Δ' ≤ ‖x - s‖ := fun s hs =>
              (hall s (htl ▸ Multiset.mem_cons_of_mem hs)).le
            clear hs₀_gt hall htl
            induction tl using Multiset.induction_on with
            | empty => simp
            | cons b bs ihb =>
              simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
              exact mul_le_mul (hall_tl b (Multiset.mem_cons_self b bs))
                (ihb fun s hs => hall_tl s (Multiset.mem_cons_of_mem hs))
                (pow_nonneg hΔ'_nonneg _)
                (hΔ'_nonneg.trans (hall_tl b (Multiset.mem_cons_self b bs)))
          rcases eq_or_lt_of_le (pow_nonneg hΔ'_nonneg tl.card) with h0 | hpos
          · have hpos_tl : 0 < (tl.map fun s => ‖x - s‖).prod := by
              have hall_pos : ∀ s ∈ tl, 0 < ‖x - s‖ := fun s hs =>
                hΔ'_nonneg.trans_lt (hall s (htl ▸ Multiset.mem_cons_of_mem hs))
              clear htl_ge hs₀_gt hall h0 htl
              induction tl using Multiset.induction_on with
              | empty => simp
              | cons b bs ihb =>
                simp only [Multiset.map_cons, Multiset.prod_cons]
                exact mul_pos (hall_pos b (Multiset.mem_cons_self b bs))
                  (ihb fun s hs => hall_pos s (Multiset.mem_cons_of_mem hs))
            rw [← h0, mul_zero]
            exact mul_pos (hΔ'_nonneg.trans_lt hs₀_gt) hpos_tl
          · calc Δ' * Δ' ^ tl.card < ‖x - s₀‖ * Δ' ^ tl.card :=
                  mul_lt_mul_of_pos_right hs₀_gt hpos
              _ ≤ ‖x - s₀‖ * (tl.map fun s => ‖x - s‖).prod :=
                  mul_le_mul_of_nonneg_left htl_ge (hΔ'_nonneg.trans hs₀_gt.le)
        have hΔ'_pow : (Δ') ^ (3 ^ k) = 3 * Δ ^ (3 ^ k) := by
          rw [show Δ' = (3 : ℝ) ^ (((3 : ℝ)⁻¹) ^ k) * Δ from rfl, mul_pow,
            ← Real.rpow_natCast ((3 : ℝ) ^ (((3 : ℝ)⁻¹) ^ k)),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
          have : ((3 : ℝ)⁻¹) ^ k * ((3 ^ k : ℕ) : ℝ) = 1 := by
            rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]
          rw [this, Real.rpow_one]
        have hev : Polynomial.aeval x Q =
            (Q.map ι).leadingCoeff * ((Q.map ι).roots.map fun s => x - s).prod := by
          have he := congr_arg (Polynomial.eval x) hQfac
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, he, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
          congr 2
          exact Multiset.map_congr rfl fun s _ => by
            simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
        have hnorm_mprod : ∀ ms : Multiset AlgCl3, ‖ms.prod‖ = (ms.map norm).prod := fun ms => by
          induction ms using Multiset.induction_on with
          | empty => simp
          | cons b bs ihb => simp [norm_mul, ihb]
        have hnorm_ev : ‖Polynomial.aeval x Q‖ =
            ‖((Nat.choose d (3 ^ k) : ℕ) : AlgCl3)‖ *
              ((Q.map ι).roots.map fun s => ‖x - s‖).prod := by
          rw [hev, norm_mul, hQmap_lead, hnorm_mprod, Multiset.map_map]; rfl
        have hch : (3 : ℝ)⁻¹ ≤ ‖((Nat.choose d (3 ^ k) : ℕ) : AlgCl3)‖ :=
          norm_choose_pow_ge k d hle hdeg
        have hgt : Δ ^ (3 ^ k) < ‖Polynomial.aeval x Q‖ := by
          rw [hnorm_ev]
          calc Δ ^ (3 ^ k) = (3 : ℝ)⁻¹ * (3 * Δ ^ (3 ^ k)) := by ring
            _ = (3 : ℝ)⁻¹ * (Δ') ^ (3 ^ k) := by rw [hΔ'_pow]
            _ < (3 : ℝ)⁻¹ * ((Q.map ι).roots.map fun s => ‖x - s‖).prod :=
                mul_lt_mul_of_pos_left hprod_gt (by positivity)
            _ ≤ ‖((Nat.choose d (3 ^ k) : ℕ) : AlgCl3)‖ *
                  ((Q.map ι).roots.map fun s => ‖x - s‖).prod :=
                mul_le_mul_of_nonneg_right hch
                  ((pow_nonneg hΔ'_nonneg _).trans hprod_gt.le)
        linarith
      obtain ⟨s, hs, hxs⟩ := hex_root
      have hs_root : Polynomial.aeval s Q = 0 := by
        have hev : Polynomial.eval s (Q.map ι) = 0 :=
          (Polynomial.mem_roots (Polynomial.map_ne_zero hQ_ne)).mp hs
        rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have hs_deg : (minpoly L s).natDegree ≤ 3 ^ k := by
        rw [← hQ_deg]
        exact Polynomial.natDegree_le_of_dvd (minpoly.dvd L s hs_root) hQ_ne
      have hΔ_le : Δ ≤ Δ' := le_mul_of_one_le_left hΔ
        (Real.one_le_rpow (by norm_num) (by positivity))
      have hs_move : ∀ g : Gal3 L, ‖g s - s‖ ≤ Δ' := by
        intro g
        have h1 : g s - s = (g s - g x) + ((g x - x) + (x - s)) := by ring
        rw [h1]
        refine (ultrametric_alg _ _).trans (max_le ?_ ?_)
        · rw [← map_sub, norm_gal_eq, norm_sub_rev]; exact hxs
        · exact (ultrametric_alg _ _).trans (max_le ((hmove g).trans hΔ_le) hxs)
      obtain ⟨a, ha, hsa⟩ := ih s hs_deg hΔ'_nonneg hs_move
      refine ⟨a, ha, ?_⟩
      have hxa : x - a = (x - s) + (s - a) := by ring
      rw [hxa]
      have hbound : (3 : ℝ) ^ ((3 / 2 : ℝ) * (1 - ((3 : ℝ)⁻¹) ^ k)) * Δ' =
          (3 : ℝ) ^ ((3 / 2 : ℝ) * (1 - ((3 : ℝ)⁻¹) ^ (k + 1))) * Δ := by
        simp only [Δ', ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        congr 2
        rw [pow_succ]; ring
      rw [← hbound]
      refine (ultrametric_alg _ _).trans (max_le ?_ hsa)
      exact hxs.trans (le_mul_of_one_le_left hΔ'_nonneg (Real.one_le_rpow (by norm_num) (by
        have : ((3 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith)))

lemma ax_lemma_nine (L : IntermediateField ℚ_[3] AlgCl3) (x : AlgCl3) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hmove : ∀ g : Gal3 L, ‖g x - x‖ ≤ Δ) :
    ∃ a ∈ L, ‖x - a‖ ≤ 9 * Δ := by
  set d := (minpoly L x).natDegree
  have hd : d ≤ 3 ^ d := (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  obtain ⟨a, ha, hxa⟩ := ax_lemma_ind L d x hd hΔ hmove
  refine ⟨a, ha, hxa.trans (mul_le_mul_of_nonneg_right ?_ hΔ)⟩
  calc (3 : ℝ) ^ ((3 / 2 : ℝ) * (1 - ((3 : ℝ)⁻¹) ^ d))
      ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : 0 ≤ ((3 : ℝ)⁻¹) ^ d := by positivity
        linarith)
    _ = 9 := by norm_num

/-- Ax–Sen–Tate density for `K_∞ = ⋃_n K_n`: any `z ∈ ℂ_3` fixed by `Gal(ℚbar_3 / K_∞)` is
approximated arbitrarily closely by elements of `K_{m+1}`. -/
noncomputable def Kinf3 : IntermediateField ℚ_[3] AlgCl3 :=
  IntermediateField.adjoin ℚ_[3] {ζ : AlgCl3 | ∃ n : ℕ, ζ ^ (3 ^ n) = 1}

lemma Kcyc_le_Kinf3 (n : ℕ) : Kcyc n ≤ Kinf3 := by
  rw [Kcyc, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  exact IntermediateField.subset_adjoin ℚ_[3] _ ⟨n, zeta3_pow_eq_one n⟩

lemma mem_Kinf3_exists_Kcyc (a : AlgCl3) (ha : a ∈ Kinf3) :
    ∃ m : ℕ, a ∈ Kcyc (m + 1) := by
  have hS : ∀ z ∈ ({ζ : AlgCl3 | ∃ n : ℕ, ζ ^ (3 ^ n) = 1} : Set AlgCl3),
      ∃ m : ℕ, z ∈ Kcyc (m + 1) := by
    rintro z ⟨n, hz⟩
    obtain ⟨k, _, rfl⟩ := (isPrimitiveRoot_zeta3 n).eq_pow_of_pow_eq_one hz
    exact ⟨n, Kcyc_mono (Nat.le_succ n)
      (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) k)⟩
  let U : IntermediateField ℚ_[3] AlgCl3 := {
    carrier := {x | ∃ m : ℕ, x ∈ Kcyc (m + 1)}
    add_mem' := by
      rintro x y ⟨m₁, hx⟩ ⟨m₂, hy⟩
      exact ⟨max m₁ m₂,
        add_mem (Kcyc_mono (by omega) hx) (Kcyc_mono (by omega) hy)⟩
    zero_mem' := ⟨0, zero_mem _⟩
    mul_mem' := by
      rintro x y ⟨m₁, hx⟩ ⟨m₂, hy⟩
      exact ⟨max m₁ m₂,
        mul_mem (Kcyc_mono (by omega) hx) (Kcyc_mono (by omega) hy)⟩
    one_mem' := ⟨0, one_mem _⟩
    inv_mem' := by rintro x ⟨m, hx⟩; exact ⟨m, inv_mem hx⟩
    algebraMap_mem' := fun q => ⟨0, (Kcyc 1).algebraMap_mem q⟩ }
  have hle : Kinf3 ≤ U := IntermediateField.adjoin_le_iff.mpr hS
  exact hle ha

lemma ax_sen_tate_Kinf3 (z : Cp3)
    (hfix : ∀ g : G3, (∀ u ∈ Kinf3, g u = u) →
      UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z = z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : AlgCl3), a ∈ Kcyc (m + 1) ∧ ‖z - (a : Cp3)‖ < ε := by
  obtain ⟨x, hx⟩ : ∃ x : AlgCl3, ‖z - (x : Cp3)‖ < ε / 10 := by
    have hd := UniformSpace.Completion.denseRange_coe (α := AlgCl3)
    rw [Metric.denseRange_iff] at hd
    obtain ⟨x, hx⟩ := hd z (ε / 10) (by linarith)
    exact ⟨x, by simpa [dist_eq_norm] using hx⟩
  have hmove : ∀ g : Gal3 Kinf3, ‖g x - x‖ ≤ ε / 10 := by
    intro g
    let g0 : G3 :=
      let _ : Algebra (⊥ : IntermediateField ℚ_[3] AlgCl3) Kinf3 :=
        (IntermediateField.inclusion bot_le).toAlgebra
      let _ : IsScalarTower (⊥ : IntermediateField ℚ_[3] AlgCl3) Kinf3 AlgCl3 :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      g.restrictScalars _
    have hg0_fix : ∀ u ∈ Kinf3, g0 u = u := fun u hu => g.commutes ⟨u, hu⟩
    have hgz : UniformSpace.Completion.map (g0 : AlgCl3 → AlgCl3) z = z := hfix g0 hg0_fix
    rw [← PadicComplex.norm_extends 3 (g x - x)]
    have hcoe : ((g x - x : AlgCl3) : Cp3) =
        UniformSpace.Completion.map (g0 : AlgCl3 → AlgCl3) ((x : Cp3) - z) + (z - (x : Cp3)) := by
      rw [cpMap_sub, hgz, cpMap_coe]
      have hgx : g0 x = g x := rfl
      rw [hgx]; push_cast; ring
    rw [hcoe]
    refine (ultrametric_cp _ _).trans (max_le ?_ hx.le)
    rw [cpMap_norm, norm_sub_rev]; exact hx.le
  obtain ⟨a, ha, hxa⟩ := ax_lemma_nine Kinf3 x (by linarith) hmove
  obtain ⟨m, hm⟩ := mem_Kinf3_exists_Kcyc a ha
  refine ⟨m, a, hm, ?_⟩
  have hza : z - (a : Cp3) = (z - (x : Cp3)) + ((x - a : AlgCl3) : Cp3) := by push_cast; ring
  rw [hza]
  refine (ultrametric_cp _ _).trans_lt (max_lt (by linarith) ?_)
  rw [PadicComplex.norm_extends]
  linarith

/-- Extension of Tate's normalized trace `tateTraceCp m : K̂_∞ → Cp3` for any `z` fixed by
`Gal(ℚbar_3 / K_∞)`. -/
lemma tateTrace_exists (z : Cp3)
    (hfix : ∀ g : G3, (∀ u ∈ Kinf3, g u = u) →
      UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z = z) (m : ℕ) :
    ∃ r : AlgCl3, r ∈ Kcyc (m + 1) ∧
      ∀ (N : ℕ), m ≤ N → ∀ (a : AlgCl3) (ha : a ∈ Kcyc (N + 1)),
        ‖(r : Cp3) - (tateTraceStep m N ⟨a, ha⟩ : Cp3)‖ ≤ 3 * ‖z - (a : Cp3)‖ := by
  have hseq : ∀ k : ℕ, ∃ (N : ℕ) (a : AlgCl3) (ha : a ∈ Kcyc (N + 1)),
      m ≤ N ∧ ‖z - (a : Cp3)‖ < ((2 : ℝ)⁻¹) ^ k := by
    intro k
    obtain ⟨N₀, a, ha, hza⟩ := ax_sen_tate_Kinf3 z hfix (ε := ((2 : ℝ)⁻¹) ^ k) (by positivity)
    exact ⟨max m N₀, a, Kcyc_mono (by omega) ha, le_max_left _ _, hza⟩
  choose Nf af haf hmN hdist using hseq
  let rf : ℕ → Kcyc (m + 1) := fun k =>
    ⟨tateTraceStep m (Nf k) ⟨af k, haf k⟩, tateTraceStep_mem (hmN k) _⟩
  have hdiff : ∀ k₁ k₂ : ℕ,
      ‖((rf k₁ : AlgCl3) - (rf k₂ : AlgCl3))‖ ≤
        3 * max ‖z - (af k₁ : Cp3)‖ ‖z - (af k₂ : Cp3)‖ := by
    intro k₁ k₂
    set M := max (Nf k₁) (Nf k₂)
    let x₁ : Kcyc (M + 1) := ⟨af k₁, Kcyc_mono (by omega) (haf k₁)⟩
    let x₂ : Kcyc (M + 1) := ⟨af k₂, Kcyc_mono (by omega) (haf k₂)⟩
    have hc1 : (rf k₁ : AlgCl3) = tateTraceStep m M x₁ :=
      (tateTraceStep_compat (hmN k₁) (le_max_left _ _) ⟨af k₁, haf k₁⟩).symm
    have hc2 : (rf k₂ : AlgCl3) = tateTraceStep m M x₂ :=
      (tateTraceStep_compat (hmN k₂) (le_max_right _ _) ⟨af k₂, haf k₂⟩).symm
    have hsub : tateTraceStep m M x₁ - tateTraceStep m M x₂ = tateTraceStep m M (x₁ - x₂) := by
      have : x₁ - x₂ = x₁ + (-1 : ℚ_[3]) • x₂ := by ext; simp [sub_eq_add_neg]
      rw [this, tateTraceStep_add, tateTraceStep_smul]; simp [sub_eq_add_neg]
    rw [hc1, hc2, hsub]
    refine (tateTraceStep_norm_le (show m ≤ M by have := hmN k₁; omega) (x₁ - x₂)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    change ‖af k₁ - af k₂‖ ≤ _
    rw [← PadicComplex.norm_extends 3 (af k₁ - af k₂)]
    have : ((af k₁ - af k₂ : AlgCl3) : Cp3) = (z - (af k₂ : Cp3)) - (z - (af k₁ : Cp3)) := by
      push_cast; ring
    rw [this, max_comm]
    exact ultrametric_sub_cp _ _
  have hcau : CauchySeq rf := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by linarith)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨K, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    have hd1 : ‖z - (af k₁ : Cp3)‖ < ε / 4 := (hdist k₁).trans_le
      ((pow_le_pow_of_le_one (by positivity) (by norm_num) hk₁).trans hK.le)
    have hd2 : ‖z - (af k₂ : Cp3)‖ < ε / 4 := (hdist k₂).trans_le
      ((pow_le_pow_of_le_one (by positivity) (by norm_num) hk₂).trans hK.le)
    have : dist (rf k₁) (rf k₂) = ‖(rf k₁ : AlgCl3) - (rf k₂ : AlgCl3)‖ := rfl
    rw [this]
    have hb := hdiff k₁ k₂
    have hm_lt : max ‖z - (af k₁ : Cp3)‖ ‖z - (af k₂ : Cp3)‖ < ε / 4 := max_lt hd1 hd2
    linarith
  have _ : CompleteSpace (Kcyc (m + 1)) := FiniteDimensional.complete ℚ_[3] (Kcyc (m + 1))
  obtain ⟨rlim, hrlim⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨rlim.1, rlim.2, fun N hN a ha => ?_⟩
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  rw [Metric.tendsto_atTop] at hrlim
  obtain ⟨K₁, hK₁⟩ := hrlim (δ / 2) (by linarith)
  obtain ⟨K₂, hK₂⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 6 by linarith)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  set k := max K₁ K₂
  have h1 : ‖(rlim : AlgCl3) - (rf k : AlgCl3)‖ < δ / 2 := by
    simpa [dist_eq_norm, norm_sub_rev] using hK₁ k (le_max_left _ _)
  have h2 : ‖z - (af k : Cp3)‖ < δ / 6 := (hdist k).trans_le
    ((pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _)).trans hK₂.le)
  set M := max (Nf k) N
  let y₁ : Kcyc (M + 1) := ⟨af k, Kcyc_mono (by omega) (haf k)⟩
  let y₂ : Kcyc (M + 1) := ⟨a, Kcyc_mono (by omega) ha⟩
  have h3 : ‖(rf k : AlgCl3) - tateTraceStep m N ⟨a, ha⟩‖ ≤
      3 * max ‖z - (af k : Cp3)‖ ‖z - (a : Cp3)‖ := by
    have hc1 : (rf k : AlgCl3) = tateTraceStep m M y₁ :=
      (tateTraceStep_compat (hmN k) (le_max_left _ _) _).symm
    have hc2 : tateTraceStep m N ⟨a, ha⟩ = tateTraceStep m M y₂ :=
      (tateTraceStep_compat hN (le_max_right _ _) _).symm
    have hsub : tateTraceStep m M y₁ - tateTraceStep m M y₂ = tateTraceStep m M (y₁ - y₂) := by
      have : y₁ - y₂ = y₁ + (-1 : ℚ_[3]) • y₂ := by ext; simp [sub_eq_add_neg]
      rw [this, tateTraceStep_add, tateTraceStep_smul]; simp [sub_eq_add_neg]
    rw [hc1, hc2, hsub]
    refine (tateTraceStep_norm_le (by omega) (y₁ - y₂)).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    change ‖af k - a‖ ≤ _
    rw [← PadicComplex.norm_extends 3 (af k - a)]
    have : ((af k - a : AlgCl3) : Cp3) = (z - (a : Cp3)) - (z - (af k : Cp3)) := by
      push_cast; ring
    rw [this, max_comm]; exact ultrametric_sub_cp _ _
  have hsplit : (rlim.1 : Cp3) - (tateTraceStep m N ⟨a, ha⟩ : Cp3) =
      ((rlim.1 - (rf k : AlgCl3) : AlgCl3) : Cp3) +
        (((rf k : AlgCl3) - tateTraceStep m N ⟨a, ha⟩ : AlgCl3) : Cp3) := by push_cast; ring
  rw [hsplit]
  refine (ultrametric_cp _ _).trans_lt ?_
  simp only [PadicComplex.norm_extends]
  have hnn : 0 ≤ ‖z - (a : Cp3)‖ := norm_nonneg _
  rcases le_total ‖z - (af k : Cp3)‖ ‖z - (a : Cp3)‖ with hle | hle
  · rw [max_eq_right hle] at h3
    exact max_lt (by linarith) (by linarith)
  · rw [max_eq_left hle] at h3
    exact max_lt (by linarith) (by linarith)

/-! ### Part 2B: `3`-adic cyclotomic character `chi3`, Iwasawa logarithm `ell3`, and Sen weights -/

lemma gal_zeta3_pow {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (n : ℕ) :
    g (zeta3 n) ^ (3 ^ n) = 1 := by
  rw [← map_pow g, zeta3_pow_eq_one, map_one g]

noncomputable def chi3ModNat {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (n : ℕ) : ℕ :=
  Classical.choose ((isPrimitiveRoot_zeta3 n).eq_pow_of_pow_eq_one (gal_zeta3_pow g n))

lemma chi3ModNat_lt {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (n : ℕ) :
    chi3ModNat g n < 3 ^ n :=
  (Classical.choose_spec ((isPrimitiveRoot_zeta3 n).eq_pow_of_pow_eq_one (gal_zeta3_pow g n))).1

lemma chi3ModNat_spec {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (n : ℕ) :
    g (zeta3 n) = zeta3 n ^ chi3ModNat g n :=
  (Classical.choose_spec
    ((isPrimitiveRoot_zeta3 n).eq_pow_of_pow_eq_one (gal_zeta3_pow g n))).2.symm

lemma zeta3_pow_eq_iff (n a b : ℕ) :
    zeta3 n ^ a = zeta3 n ^ b ↔ (a : ZMod (3 ^ n)) = (b : ZMod (3 ^ n)) := by
  have hprim := isPrimitiveRoot_zeta3 n
  have hpos : 0 < 3 ^ n := by positivity
  have hmod : ∀ k : ℕ, zeta3 n ^ k = zeta3 n ^ (k % 3 ^ n) := fun k => by
    conv_lhs => rw [← Nat.mod_add_div k (3 ^ n)]
    rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
  rw [hmod a, hmod b, ZMod.natCast_eq_natCast_iff' a b (3 ^ n)]
  constructor
  · intro heq
    have hzn : zeta3 n ≠ 0 := by
      intro h0; have := norm_zeta3 n; rw [h0, norm_zero] at this; norm_num at this
    rcases le_total (a % 3 ^ n) (b % 3 ^ n) with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have h1 : zeta3 n ^ d = 1 := by
        have : zeta3 n ^ (a % 3 ^ n) * zeta3 n ^ d = zeta3 n ^ (a % 3 ^ n) * 1 := by
          rw [← pow_add, ← hd, heq, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero _ hzn) this
      obtain ⟨q, hq⟩ := hprim.dvd_of_pow_eq_one d h1
      have : d < 3 ^ n := by have := Nat.mod_lt b hpos; omega
      have hq0 : q = 0 := by nlinarith
      subst hq0; simp at hq; omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have h1 : zeta3 n ^ d = 1 := by
        have : zeta3 n ^ (b % 3 ^ n) * zeta3 n ^ d = zeta3 n ^ (b % 3 ^ n) * 1 := by
          rw [← pow_add, ← hd, heq, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero _ hzn) this
      obtain ⟨q, hq⟩ := hprim.dvd_of_pow_eq_one d h1
      have : d < 3 ^ n := by have := Nat.mod_lt a hpos; omega
      have hq0 : q = 0 := by nlinarith
      subst hq0; simp at hq; omega
  · intro h; rw [h]

lemma chi3Mod_mul {L : IntermediateField ℚ_[3] AlgCl3} (g₁ g₂ : Gal3 L) (n : ℕ) :
    ((chi3ModNat (g₁ * g₂) n : ℕ) : ZMod (3 ^ n)) =
      (chi3ModNat g₁ n : ZMod (3 ^ n)) * (chi3ModNat g₂ n : ZMod (3 ^ n)) := by
  rw [← Nat.cast_mul, ← zeta3_pow_eq_iff, ← chi3ModNat_spec]
  change g₁ (g₂ (zeta3 n)) = _
  rw [chi3ModNat_spec g₂, map_pow, chi3ModNat_spec g₁, ← pow_mul, mul_comm]

lemma chi3Mod_one {L : IntermediateField ℚ_[3] AlgCl3} (n : ℕ) :
    ((chi3ModNat (1 : Gal3 L) n : ℕ) : ZMod (3 ^ n)) = 1 := by
  rw [← Nat.cast_one, ← zeta3_pow_eq_iff, pow_one, ← chi3ModNat_spec]; rfl

lemma chi3Mod_compat {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) {m n : ℕ} (h : m ≤ n) :
    ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ m)) (chi3ModNat g n : ZMod (3 ^ n)) =
      (chi3ModNat g m : ZMod (3 ^ m)) := by
  simp only [map_natCast]
  rw [← zeta3_pow_eq_iff, ← chi3ModNat_spec, ← zeta3_pow_sub h, map_pow,
    chi3ModNat_spec g n, ← pow_mul, mul_comm, pow_mul]

lemma int_three_pow_dvd_of_zmod_eq (i a b : ℕ)
    (h : (a : ZMod (3 ^ i)) = (b : ZMod (3 ^ i))) :
    (3 : ℤ) ^ i ∣ (a : ℤ) - (b : ℤ) := by
  have hd : ((3 ^ i : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd

noncomputable def chi3Val {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) : ℤ_[3] :=
  PadicInt.ofIntSeq (fun n => (chi3ModNat g n : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n => (chi3ModNat g n : ℤ)) 3 fun i => by
      have hc := chi3Mod_compat g (Nat.le_succ i)
      simp only [map_natCast] at hc
      simpa only [Nat.cast_ofNat] using int_three_pow_dvd_of_zmod_eq i _ _ hc)

lemma toZModPow_chi3Val {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (n : ℕ) :
    PadicInt.toZModPow n (chi3Val g) = (chi3ModNat g n : ZMod (3 ^ n)) := by
  have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun k => (chi3ModNat g k : ℤ)) 3
    (fun i => by
      have hc := chi3Mod_compat g (Nat.le_succ i)
      simp only [map_natCast] at hc
      simpa only [Nat.cast_ofNat] using int_three_pow_dvd_of_zmod_eq i _ _ hc) n
  rw [Int.cast_natCast] at h
  exact h

lemma chi3Val_mul {L : IntermediateField ℚ_[3] AlgCl3} (g₁ g₂ : Gal3 L) :
    chi3Val (g₁ * g₂) = chi3Val g₁ * chi3Val g₂ := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [map_mul, toZModPow_chi3Val, toZModPow_chi3Val, toZModPow_chi3Val, chi3Mod_mul]

lemma chi3Val_one {L : IntermediateField ℚ_[3] AlgCl3} : chi3Val (1 : Gal3 L) = 1 := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [map_one, toZModPow_chi3Val, chi3Mod_one]

noncomputable def chi3 (L : IntermediateField ℚ_[3] AlgCl3) : Gal3 L →* ℤ_[3]ˣ where
  toFun g := {
    val := chi3Val g
    inv := chi3Val g⁻¹
    val_inv := by rw [← chi3Val_mul, mul_inv_cancel, chi3Val_one]
    inv_val := by rw [← chi3Val_mul, inv_mul_cancel, chi3Val_one] }
  map_one' := Units.ext chi3Val_one
  map_mul' g₁ g₂ := Units.ext (chi3Val_mul g₁ g₂)

lemma toZModPow_chi3 {L : IntermediateField ℚ_[3] AlgCl3} (g : Gal3 L) (n : ℕ) :
    PadicInt.toZModPow n (chi3 L g : ℤ_[3]) = (chi3ModNat g n : ZMod (3 ^ n)) :=
  toZModPow_chi3Val g n

lemma padic_cast_toZModPow {m n : ℕ} (h : m ≤ n) (x : ℤ_[3]) :
    ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ m)) (PadicInt.toZModPow n x) =
      PadicInt.toZModPow m x := by
  rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow m n h]

lemma appr_cast_zmodPow (x : ℤ_[3]) (n : ℕ) :
    ((PadicInt.appr x n : ℕ) : ZMod (3 ^ n)) = PadicInt.toZModPow n x := by
  have hs := PadicInt.appr_spec n x
  have hk : x - (PadicInt.appr x n : ℤ_[3]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rwa [PadicInt.ker_toZModPow]
  rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hk
  exact hk.symm

lemma isCyclotomicChar_chi3 (L : IntermediateField ℚ_[3] AlgCl3) :
    IsCyclotomicChar 3 L (chi3 L) := by
  intro n ζ hζ g
  obtain ⟨k, _, rfl⟩ := (isPrimitiveRoot_zeta3 n).eq_pow_of_pow_eq_one hζ
  have heq : zeta3 n ^ chi3ModNat g n = zeta3 n ^ PadicInt.appr (chi3 L g : ℤ_[3]) n := by
    rw [zeta3_pow_eq_iff, appr_cast_zmodPow, toZModPow_chi3]
  rw [map_pow, chi3ModNat_spec, heq, ← pow_mul, mul_comm _ k, pow_mul]

lemma isCyclotomicChar_unique (L : IntermediateField ℚ_[3] AlgCl3)
    {χ : Gal3 L →* ℤ_[3]ˣ} (hχ : IsCyclotomicChar 3 L χ) : χ = chi3 L := by
  ext g : 1
  refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)
  rw [← appr_cast_zmodPow, toZModPow_chi3, ← zeta3_pow_eq_iff,
    ← hχ n (zeta3 n) (zeta3_pow_eq_one n) g, chi3ModNat_spec]

lemma chi3_eq_of_zeta3 {L : IntermediateField ℚ_[3] AlgCl3} {g : Gal3 L} {u : ℤ_[3]}
    (h : ∀ n : ℕ, g (zeta3 n) = zeta3 n ^ PadicInt.appr u n) : (chi3 L g : ℤ_[3]) = u := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [toZModPow_chi3, ← appr_cast_zmodPow, ← zeta3_pow_eq_iff, ← chi3ModNat_spec, h n]

lemma nhds_one_gal_has_fix {L : IntermediateField ℚ_[3] AlgCl3}
    (g : Gal3 L) (n : ℕ) :
    {h : Gal3 L | h (zeta3 n) = g (zeta3 n)} ∈ nhds g := by
  have h1 : {h : Gal3 L | h (zeta3 n) = zeta3 n} ∈ nhds (1 : Gal3 L) := by
    let E0 := IntermediateField.adjoin L ({zeta3 n} : Set AlgCl3)
    have _ : FiniteDimensional L E0 :=
      IntermediateField.adjoin.finiteDimensional
        (IsIntegral.tower_top (R := ℚ_[3]) (isIntegral_zeta3 n))
    refine Filter.mem_of_superset
      (E0.fixingSubgroup_isOpen.mem_nhds E0.fixingSubgroup.one_mem) fun h hh => ?_
    exact hh ⟨zeta3 n, IntermediateField.mem_adjoin_simple_self L (zeta3 n)⟩
  have hcont : Continuous (fun h : Gal3 L => g⁻¹ * h) := continuous_const.mul continuous_id
  have hpre : (fun h : Gal3 L => g⁻¹ * h) ⁻¹' {u : Gal3 L | u (zeta3 n) = zeta3 n} ∈ nhds g := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa using h1
  refine Filter.mem_of_superset hpre fun h hh => ?_
  change g⁻¹ (h (zeta3 n)) = zeta3 n at hh
  have := congr_arg g hh
  simpa using this

lemma chi3_open_mod (g₀ : G3) (n : ℕ) :
    ∃ U ∈ nhds g₀, ∀ g ∈ U,
      PadicInt.toZModPow n (chi3 ⊥ g : ℤ_[3]) = PadicInt.toZModPow n (chi3 ⊥ g₀ : ℤ_[3]) := by
  refine ⟨{g : G3 | g (zeta3 n) = g₀ (zeta3 n)}, nhds_one_gal_has_fix g₀ n, fun g hg => ?_⟩
  change g (zeta3 n) = g₀ (zeta3 n) at hg
  rw [toZModPow_chi3, toZModPow_chi3, ← zeta3_pow_eq_iff,
    ← chi3ModNat_spec, ← chi3ModNat_spec, hg]

/-- Teichmüller sign `omega3 : G3 →* ℤ_[3]ˣ` valued in `{1, -1}` and principal part `chi1`. -/
lemma zmod3_unit_eq (x : ZMod 3) (hx : x ≠ 0) : x = 1 ∨ x = 2 := by
  have hv1 : (1 : ZMod 3).val = 1 := ZMod.val_one 3
  have hv2 : (2 : ZMod 3).val = 2 := ZMod.val_natCast_of_lt (show (2 : ℕ) < 3 by norm_num)
  rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 by have := x.val_lt; omega) with h | h | h
  · exact absurd ((ZMod.val_eq_zero x).mp h) hx
  · exact Or.inl (ZMod.val_injective 3 (h.trans hv1.symm))
  · exact Or.inr (ZMod.val_injective 3 (h.trans hv2.symm))

lemma zmod3_one_ne_two : (1 : ZMod 3) ≠ 2 := fun h => by
  have hv := congr_arg ZMod.val h
  have hv1 : (1 : ZMod 3).val = 1 := ZMod.val_one 3
  have hv2 : (2 : ZMod 3).val = 2 := ZMod.val_natCast_of_lt (show (2 : ℕ) < 3 by norm_num)
  omega

lemma zmod3_two_mul_two : (2 : ZMod 3) * 2 = 1 := by
  have : ((2 : ZMod 3) * 2) = ((4 : ℕ) : ZMod 3) := by norm_num
  have h4 : ((4 : ℕ) : ZMod 3) = ((1 + 3 : ℕ) : ZMod 3) := rfl
  rw [this, h4, Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero]

lemma zmod3_neg_one : (-1 : ZMod 3) = 2 := by
  have : (-1 : ZMod 3) + 1 = 2 + 1 := by
    rw [neg_add_cancel]
    have h21 : (2 : ZMod 3) + 1 = ((3 : ℕ) : ZMod 3) := by norm_num
    rw [h21, CharP.cast_eq_zero]
  exact add_right_cancel this

noncomputable def omega3 : G3 →* ℤ_[3]ˣ where
  toFun g := if PadicInt.toZMod (chi3 ⊥ g : ℤ_[3]) = 1 then 1 else -1
  map_one' := by
    have : PadicInt.toZMod (1 : ℤ_[3]) = 1 := map_one _
    simp [this]
  map_mul' g₁ g₂ := by
    have hu : ∀ u : ℤ_[3]ˣ, PadicInt.toZMod (u : ℤ_[3]) = 1 ∨
        PadicInt.toZMod (u : ℤ_[3]) = 2 := fun u =>
      zmod3_unit_eq _ (Units.map (PadicInt.toZMod (p := 3)).toMonoidHom u).ne_zero
    simp only [map_mul, Units.val_mul]
    rcases hu (chi3 ⊥ g₁) with h1 | h1 <;> rcases hu (chi3 ⊥ g₂) with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2, zmod3_one_ne_two.symm]
    · simp [h1, h2, zmod3_one_ne_two.symm]
    · simp [h1, h2, zmod3_two_mul_two, zmod3_one_ne_two.symm]

noncomputable def chi1 : G3 →* ℤ_[3]ˣ where
  toFun g := chi3 ⊥ g * (omega3 g)⁻¹
  map_one' := by simp
  map_mul' g₁ g₂ := by
    ext
    simp only [Units.val_mul, map_mul, mul_inv_rev]
    ring

lemma toZMod_chi1 (g : G3) : PadicInt.toZMod (chi1 g : ℤ_[3]) = 1 := by
  have hu : PadicInt.toZMod (chi3 ⊥ g : ℤ_[3]) = 1 ∨ PadicInt.toZMod (chi3 ⊥ g : ℤ_[3]) = 2 :=
    zmod3_unit_eq _ (Units.map (PadicInt.toZMod (p := 3)).toMonoidHom (chi3 ⊥ g)).ne_zero
  change PadicInt.toZMod ((chi3 ⊥ g : ℤ_[3]) * (((omega3 g)⁻¹ : ℤ_[3]ˣ) : ℤ_[3])) = 1
  rw [map_mul]
  unfold omega3
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rcases hu with h | h
  · simp [h]
  · rw [if_neg (by rw [h]; exact zmod3_one_ne_two.symm), inv_neg, inv_one, Units.val_neg,
      Units.val_one, map_neg, map_one, h, zmod3_neg_one, zmod3_two_mul_two]

lemma chi1_eq_chi3_of_fix_Kcyc1 {g : G3} (hg : g (zeta3 1) = zeta3 1) :
    chi1 g = chi3 ⊥ g := by
  have hmod1 : PadicInt.toZModPow 1 (chi3 ⊥ g : ℤ_[3]) = ((1 : ℕ) : ZMod (3 ^ 1)) := by
    rw [toZModPow_chi3, ← zeta3_pow_eq_iff, ← chi3ModNat_spec, hg, pow_one]
  rw [Nat.cast_one] at hmod1
  have htoZ : PadicInt.toZMod (chi3 ⊥ g : ℤ_[3]) = 1 := by
    have hsub : (chi3 ⊥ g : ℤ_[3]) - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      rw [RingHom.mem_ker, map_sub, hmod1, map_one, sub_self]
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hsub
    exact hsub
  have hom : omega3 g = 1 := by simp [omega3, htoZ]
  simp [chi1, hom]

/-- Lifting-the-Exponent: `4 ^ (3 ^ n) ≡ 1 + 3 ^ (n + 1) (mod 3 ^ (n + 2))`, whence `{4 ^ k}`
are all `u ∈ ZMod (3 ^ (n + 1))` with `u ≡ 1 (mod 3)`. -/
lemma four_pow_three_pow (n : ℕ) :
    ∃ t : ℕ, 4 ^ (3 ^ n) = 1 + 3 ^ (n + 1) * (1 + 3 * t) := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    set a := 1 + 3 * t
    refine ⟨t + a ^ 2 * 3 ^ n + a ^ 3 * 3 ^ (2 * n), ?_⟩
    rw [pow_succ, pow_mul, ht]
    have h1 : (3 ^ (n + 1)) ^ 2 = 3 ^ (n + 2) * 3 ^ n := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h2 : (3 ^ (n + 1)) ^ 3 = 3 ^ (n + 2) * (3 * 3 ^ (2 * n)) := by
      rw [← pow_mul, ← pow_succ', ← pow_add]; congr 1; omega
    calc (1 + 3 ^ (n + 1) * a) ^ 3
        = 1 + 3 * 3 ^ (n + 1) * a + 3 * (3 ^ (n + 1)) ^ 2 * a ^ 2 +
            (3 ^ (n + 1)) ^ 3 * a ^ 3 := by ring
      _ = 1 + 3 ^ (n + 2) * a + 3 * (3 ^ (n + 2) * 3 ^ n) * a ^ 2 +
            (3 ^ (n + 2) * (3 * 3 ^ (2 * n))) * a ^ 3 := by
          rw [h1, h2, ← pow_succ']
      _ = 1 + 3 ^ (n + 2) * (1 + 3 * (t + a ^ 2 * 3 ^ n + a ^ 3 * 3 ^ (2 * n))) := by
          simp only [a]; ring

lemma four_pow_mod_inj (n : ℕ) {a b : ℕ} (ha : a < 3 ^ n) (hb : b < 3 ^ n)
    (h : ((4 : ZMod (3 ^ (n + 1))) ^ a) = (4 : ZMod (3 ^ (n + 1))) ^ b) : a = b := by
  have hdvd_ord : ∀ d : ℕ, (4 : ZMod (3 ^ (n + 1))) ^ d = 1 → 3 ^ n ∣ d := by
    clear ha hb h a b
    induction n with
    | zero => simp
    | succ n ih =>
      intro d hd
      have hcast := congr_arg
        (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (n + 1))) (ZMod (3 ^ (n + 1)))) hd
      simp only [map_pow, map_ofNat, map_one] at hcast
      obtain ⟨q, rfl⟩ := ih d hcast
      by_cases h3 : 3 ∣ q
      · obtain ⟨s, rfl⟩ := h3; exact ⟨s, by rw [pow_succ]; ring⟩
      · exfalso
        obtain ⟨t, ht⟩ := four_pow_three_pow n
        have h1 : 3 ^ (n + 2) ∣ (4 ^ (3 ^ n)) ^ q - 1 := by
          have hz : (((4 ^ (3 ^ n)) ^ q : ℕ) : ZMod (3 ^ (n + 2))) = 1 := by
            simpa [← pow_mul] using hd
          have hge : 1 ≤ (4 ^ (3 ^ n)) ^ q := Nat.one_le_pow _ _ (by positivity)
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hge, hz, Nat.cast_one, sub_self]
        set c := 3 ^ (n + 1) * (1 + 3 * t)
        have hbin : (1 + c) ^ q = ∑ k ∈ Finset.range (q + 1), q.choose k * c ^ k := by
          rw [add_comm, add_pow]
          exact Finset.sum_congr rfl fun k _ => by
            rw [one_pow, mul_one, mul_comm (c ^ k), Nat.cast_id]
        have hsplit : (1 + c) ^ q - 1 =
            q * c + ∑ k ∈ Finset.Ico 2 (q + 1), q.choose k * c ^ k := by
          rcases eq_or_ne q 0 with rfl | hq0
          · exact absurd (dvd_zero 3) h3
          · have hq1 : 2 ≤ q + 1 := by omega
            have hr : Finset.range (q + 1) = insert 0 (insert 1 (Finset.Ico 2 (q + 1))) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hbin, hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
            simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one]
            omega
        have htail : 3 ^ (n + 2) ∣ ∑ k ∈ Finset.Ico 2 (q + 1), q.choose k * c ^ k := by
          refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right ?_ _
          have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk2
          rw [pow_add c 2 r]
          refine dvd_mul_of_dvd_left ?_ _
          simp only [c, mul_pow, ← pow_mul]
          refine dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
        rw [ht, hsplit] at h1
        have hqc : 3 ^ (n + 2) ∣ q * (3 ^ (n + 1) * (1 + 3 * t)) :=
          (Nat.dvd_add_iff_left htail).mpr h1
        have hq3 : 3 ∣ q * (1 + 3 * t) := by
          have : 3 ^ (n + 1) * 3 ∣ 3 ^ (n + 1) * (q * (1 + 3 * t)) := by
            rw [← pow_succ]; simpa [mul_left_comm, mul_comm, mul_assoc] using hqc
          exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp this
        rcases Nat.prime_three.dvd_mul.mp hq3 with hq | ht3
        · exact h3 hq
        · omega
  have hu4 : IsUnit (4 : ZMod (3 ^ (n + 1))) := by
    refine (ZMod.isUnit_iff_coprime 4 (3 ^ (n + 1))).mpr ?_
    exact Nat.Coprime.pow_right _ (by norm_num)
  rcases le_total a b with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 : (4 : ZMod (3 ^ (n + 1))) ^ d = 1 :=
      (hu4.pow a).mul_left_cancel (by rw [← pow_add, h, mul_one])
    obtain ⟨q, hq⟩ := hdvd_ord d h1
    have : d < 3 ^ n := by omega
    have hq0 : q = 0 := by nlinarith
    subst hq0; simp at hq; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 : (4 : ZMod (3 ^ (n + 1))) ^ d = 1 :=
      (hu4.pow b).mul_left_cancel (by rw [← pow_add, h, mul_one])
    obtain ⟨q, hq⟩ := hdvd_ord d h1
    have : d < 3 ^ n := by omega
    have hq0 : q = 0 := by nlinarith
    subst hq0; simp at hq; omega

lemma exists_unique_four_pow_mod (n : ℕ) (u : ZMod (3 ^ (n + 1)))
    (hu : ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3) u = 1) :
    ∃ k < 3 ^ n, (4 : ZMod (3 ^ (n + 1))) ^ k = u := by
  let S : Type := {x : ZMod (3 ^ (n + 1)) //
    ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3) x = 1}
  have _ : Fintype S := Subtype.fintype _
  let f : Fin (3 ^ n) → S := fun k => ⟨(4 : ZMod (3 ^ (n + 1))) ^ k.1, by
    simp only [map_pow, map_ofNat]
    have : (4 : ZMod 3) = 1 := by
      have h4 : (4 : ZMod 3) = ((1 + 3 : ℕ) : ZMod 3) := by norm_num
      rw [h4, Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero]
    rw [this, one_pow]⟩
  have hinj : Function.Injective f := fun k₁ k₂ h =>
    Fin.ext (four_pow_mod_inj n k₁.2 k₂.2 (congr_arg Subtype.val h))
  let e : S ≃ Fin (3 ^ n) := {
    toFun := fun x => ⟨x.1.val / 3, by
      have hlt : x.1.val < 3 ^ n * 3 := by simpa only [pow_succ] using x.1.val_lt
      omega⟩
    invFun := fun k => ⟨((1 + 3 * k.1 : ℕ) : ZMod (3 ^ (n + 1))), by
      rw [map_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        show ((3 : ℕ) : ZMod 3) = 0 from ZMod.natCast_self 3, zero_mul, add_zero]⟩
    left_inv := fun x => by
      have hmod : x.1.val % 3 = 1 := by
        have h1 : ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3)
            ((x.1.val : ℕ) : ZMod (3 ^ (n + 1))) = 1 := by
          rw [ZMod.natCast_zmod_val]; exact x.2
        rw [map_natCast] at h1
        have hv := congr_arg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_one 3] at hv
        exact hv
      ext
      have hval : 1 + 3 * (x.1.val / 3) = x.1.val := by omega
      change ((1 + 3 * (x.1.val / 3) : ℕ) : ZMod (3 ^ (n + 1))) = x.1
      rw [hval, ZMod.natCast_zmod_val]
    right_inv := fun k => by
      ext
      have hlt : 1 + 3 * k.1 < 3 ^ (n + 1) := by
        have hk : k.1 < 3 ^ n := k.2
        have hp : 3 ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
        omega
      simp only [ZMod.val_natCast_of_lt hlt]
      omega }
  have hcard : Fintype.card (Fin (3 ^ n)) = Fintype.card S := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2
  obtain ⟨k, hk⟩ := hsurj ⟨u, hu⟩
  exact ⟨k.1, k.2, congr_arg Subtype.val hk⟩

lemma four_pow_zmod_period (n a : ℕ) :
    (4 : ZMod (3 ^ (n + 1))) ^ a = (4 : ZMod (3 ^ (n + 1))) ^ (a % 3 ^ n) := by
  obtain ⟨t, ht⟩ := four_pow_three_pow n
  have h1 : (4 : ZMod (3 ^ (n + 1))) ^ (3 ^ n) = 1 := by
    have : (((4 ^ (3 ^ n) : ℕ) : ZMod (3 ^ (n + 1)))) = 1 := by
      rw [ht, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        show ((3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 1))) = 0 from ZMod.natCast_self _,
        zero_mul, add_zero]
    simpa using this
  conv_lhs => rw [← Nat.mod_add_div a (3 ^ n)]
  rw [pow_add (4 : ZMod (3 ^ (n + 1))), pow_mul, h1, one_pow, mul_one]

lemma toZModPow_chi1_mod3 (g : G3) (n : ℕ) :
    ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3)
      (PadicInt.toZModPow (n + 1) (chi1 g : ℤ_[3])) = 1 := by
  have hc := padic_cast_toZModPow (show 1 ≤ n + 1 by omega) (chi1 g : ℤ_[3])
  have h1 : PadicInt.toZModPow 1 (chi1 g : ℤ_[3]) = 1 := by
    have hsub : (chi1 g : ℤ_[3]) - 1 ∈ RingHom.ker (PadicInt.toZMod) := by
      rw [RingHom.mem_ker, map_sub, toZMod_chi1, map_one, sub_self]
    have hker1 : RingHom.ker (PadicInt.toZModPow (p := 3) 1) =
        RingHom.ker (PadicInt.toZMod (p := 3)) := by
      rw [PadicInt.ker_toZModPow, pow_one, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    rw [← hker1, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hsub
    exact hsub
  let e1 : ZMod (3 ^ 1) →+* ZMod 3 := ZMod.castHom (by norm_num) (ZMod 3)
  have h2 := congr_arg e1 hc
  rw [h1, map_one, ← RingHom.comp_apply, ZMod.castHom_comp] at h2
  exact h2

noncomputable def ell3ModNat (g : G3) (n : ℕ) : ℕ :=
  Classical.choose (exists_unique_four_pow_mod n
    (PadicInt.toZModPow (n + 1) (chi1 g : ℤ_[3])) (toZModPow_chi1_mod3 g n))

lemma ell3ModNat_lt (g : G3) (n : ℕ) : ell3ModNat g n < 3 ^ n :=
  (Classical.choose_spec (exists_unique_four_pow_mod n
    (PadicInt.toZModPow (n + 1) (chi1 g : ℤ_[3])) (toZModPow_chi1_mod3 g n))).1

lemma ell3ModNat_spec (g : G3) (n : ℕ) :
    (4 : ZMod (3 ^ (n + 1))) ^ ell3ModNat g n =
      PadicInt.toZModPow (n + 1) (chi1 g : ℤ_[3]) :=
  (Classical.choose_spec (exists_unique_four_pow_mod n
    (PadicInt.toZModPow (n + 1) (chi1 g : ℤ_[3])) (toZModPow_chi1_mod3 g n))).2

lemma ell3Mod_compat (g : G3) {m n : ℕ} (h : m ≤ n) :
    ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ m)) (ell3ModNat g n : ZMod (3 ^ n)) =
      (ell3ModNat g m : ZMod (3 ^ m)) := by
  simp only [map_natCast]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ell3ModNat_lt g m)]
  refine four_pow_mod_inj m (Nat.mod_lt _ (by positivity)) (ell3ModNat_lt g m) ?_
  rw [← four_pow_zmod_period, ell3ModNat_spec]
  have hc := congr_arg (ZMod.castHom (pow_dvd_pow 3 (Nat.succ_le_succ h)) (ZMod (3 ^ (m + 1))))
    (ell3ModNat_spec g n)
  rw [map_pow, map_ofNat, padic_cast_toZModPow (Nat.succ_le_succ h)] at hc
  exact hc

noncomputable def ell3Val (g : G3) : ℤ_[3] :=
  PadicInt.ofIntSeq (fun n => (ell3ModNat g n : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n => (ell3ModNat g n : ℤ)) 3 fun i => by
      have hc := ell3Mod_compat g (Nat.le_succ i)
      simp only [map_natCast] at hc
      simpa only [Nat.cast_ofNat] using int_three_pow_dvd_of_zmod_eq i _ _ hc)

lemma toZModPow_ell3Val (g : G3) (n : ℕ) :
    PadicInt.toZModPow n (ell3Val g) = (ell3ModNat g n : ZMod (3 ^ n)) := by
  have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun k => (ell3ModNat g k : ℤ)) 3
    (fun i => by
      have hc := ell3Mod_compat g (Nat.le_succ i)
      simp only [map_natCast] at hc
      simpa only [Nat.cast_ofNat] using int_three_pow_dvd_of_zmod_eq i _ _ hc) n
  rw [Int.cast_natCast] at h
  exact h

lemma ell3Val_mul (g₁ g₂ : G3) : ell3Val (g₁ * g₂) = ell3Val g₁ + ell3Val g₂ := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [map_add, toZModPow_ell3Val, toZModPow_ell3Val, toZModPow_ell3Val, ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ell3ModNat_lt _ n)]
  refine four_pow_mod_inj n (ell3ModNat_lt _ n) (Nat.mod_lt _ (by positivity)) ?_
  rw [← four_pow_zmod_period, pow_add (4 : ZMod (3 ^ (n + 1))), ell3ModNat_spec,
    ell3ModNat_spec, ell3ModNat_spec, ← map_mul, ← Units.val_mul, map_mul chi1]

lemma ell3Val_one : ell3Val 1 = 0 := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [map_zero, toZModPow_ell3Val, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (ell3ModNat_lt 1 n), Nat.zero_mod]
  refine four_pow_mod_inj n (ell3ModNat_lt 1 n) (by positivity) ?_
  rw [pow_zero, ell3ModNat_spec, map_one, Units.val_one, map_one]

lemma four_pow_appr_ell3 (g : G3) (n : ℕ) :
    (4 : ZMod (3 ^ (n + 1))) ^ PadicInt.appr (ell3Val g) n =
      PadicInt.toZModPow (n + 1) (chi1 g : ℤ_[3]) := by
  have heq : PadicInt.appr (ell3Val g) n % 3 ^ n = ell3ModNat g n := by
    have h : ((PadicInt.appr (ell3Val g) n : ℕ) : ZMod (3 ^ n)) =
        (ell3ModNat g n : ZMod (3 ^ n)) := by
      rw [appr_cast_zmodPow, toZModPow_ell3Val]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ell3ModNat_lt g n)] at h
    exact h
  rw [four_pow_zmod_period, heq, ell3ModNat_spec]

lemma ell3_open_mod (g₀ : G3) (n : ℕ) :
    ∃ U ∈ nhds g₀, ∀ g ∈ U,
      PadicInt.toZModPow n (ell3Val g) = PadicInt.toZModPow n (ell3Val g₀) := by
  obtain ⟨U, hU, hmod⟩ := chi3_open_mod g₀ (n + 1)
  refine ⟨U, hU, fun g hg => ?_⟩
  have h1 : PadicInt.toZMod (chi3 ⊥ g : ℤ_[3]) = PadicInt.toZMod (chi3 ⊥ g₀ : ℤ_[3]) := by
    have hc := congr_arg (ZMod.castHom (pow_dvd_pow 3 (show 1 ≤ n + 1 by omega)) (ZMod (3 ^ 1)))
      (hmod g hg)
    rw [padic_cast_toZModPow (show 1 ≤ n + 1 by omega),
      padic_cast_toZModPow (show 1 ≤ n + 1 by omega)] at hc
    have hsub : (chi3 ⊥ g : ℤ_[3]) - (chi3 ⊥ g₀ : ℤ_[3]) ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      rw [RingHom.mem_ker, map_sub, hc, sub_self]
    rwa [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
  have hom : omega3 g = omega3 g₀ := by simp only [omega3, MonoidHom.coe_mk, OneHom.coe_mk, h1]
  have hchi1 : PadicInt.toZModPow (n + 1) (chi1 g : ℤ_[3]) =
      PadicInt.toZModPow (n + 1) (chi1 g₀ : ℤ_[3]) := by
    simp only [chi1, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, map_mul, hmod g hg, hom]
  have he : ell3ModNat g n = ell3ModNat g₀ n :=
    four_pow_mod_inj n (ell3ModNat_lt g n) (ell3ModNat_lt g₀ n)
      (by rw [ell3ModNat_spec, ell3ModNat_spec, hchi1])
  rw [toZModPow_ell3Val, toZModPow_ell3Val, he]

lemma ell3_zero_of_fix_Kinf3 {g : G3} (hg : ∀ z ∈ Kinf3, g z = z) : ell3Val g = 0 := by
  have hchi : chi3 ⊥ g = 1 := by
    refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)
    rw [Units.val_one, map_one, ← Nat.cast_one (R := ZMod (3 ^ n)), toZModPow_chi3,
      ← zeta3_pow_eq_iff, ← chi3ModNat_spec,
      hg (zeta3 n) (Kcyc_le_Kinf3 n (IntermediateField.mem_adjoin_simple_self _ _)), pow_one]
  have hom : omega3 g = 1 := by simp [omega3, hchi]
  have hc1 : chi1 g = 1 := by simp [chi1, hchi, hom]
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [map_zero, toZModPow_ell3Val, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (ell3ModNat_lt g n), Nat.zero_mod]
  refine four_pow_mod_inj n (ell3ModNat_lt g n) (by positivity) ?_
  rw [pow_zero, ell3ModNat_spec, hc1, Units.val_one, map_one]

/-- Single Kummer extension step used in `exists_gal_fix_and_chi3`. -/
lemma exists_gal_fix_kummer_step {B B1 : IntermediateField ℚ_[3] AlgCl3}
    (hBB1 : B ≤ B1) [FiniteDimensional ℚ_[3] B] [FiniteDimensional ℚ_[3] B1]
    (hfr : Module.finrank ℚ_[3] B1 = 3 * Module.finrank ℚ_[3] B)
    {n j : ℕ} (hzB : zeta3 (n + j) ∈ B) (hzB1 : zeta3 (n + j + 1) ∈ B1)
    (hB1_gen : ∀ (E : IntermediateField B AlgCl3), zeta3 (n + j + 1) ∈ E → ∀ y ∈ B1, y ∈ E)
    (σ : B →ₐ[ℚ_[3]] AlgCl3)
    (hσz : σ ⟨zeta3 (n + j), hzB⟩ = zeta3 (n + j) ^ (1 + 3 ^ n)) :
    ∃ τ : B1 →ₐ[ℚ_[3]] AlgCl3,
      (∀ x : B, τ ⟨x.1, hBB1 x.2⟩ = σ x) ∧
      τ ⟨zeta3 (n + j + 1), hzB1⟩ = zeta3 (n + j + 1) ^ (1 + 3 ^ n) := by
  let _ : Algebra B B1 := (IntermediateField.inclusion hBB1).toAlgebra
  have _ : IsScalarTower ℚ_[3] B B1 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hdeg3 : Module.finrank B B1 = 3 := by
    have hm := Module.finrank_mul_finrank ℚ_[3] B B1
    have hpos : 0 < Module.finrank ℚ_[3] B := Module.finrank_pos
    nlinarith
  let E1 : IntermediateField B AlgCl3 :=
    IntermediateField.adjoin B ({zeta3 (n + j + 1)} : Set AlgCl3)
  have hB1_E1 : ∀ y ∈ B1, y ∈ E1 :=
    hB1_gen E1 (IntermediateField.mem_adjoin_simple_self B (zeta3 (n + j + 1)))
  let zB : B := ⟨zeta3 (n + j), hzB⟩
  let P : Polynomial B := Polynomial.X ^ 3 - Polynomial.C zB
  have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C zB (by omega)
  have hP_ae : Polynomial.aeval (zeta3 (n + j + 1)) P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change zeta3 (n + j + 1) ^ 3 - zeta3 (n + j) = 0
    rw [zeta3_cube, sub_self]
  have hiz : IsIntegral B (zeta3 (n + j + 1)) := ⟨P, hP_mon, hP_ae⟩
  have hmin_dvd : minpoly B (zeta3 (n + j + 1)) ∣ P := minpoly.dvd B _ hP_ae
  have hmin_deg : (minpoly B (zeta3 (n + j + 1))).natDegree = 3 := by
    have hle : (minpoly B (zeta3 (n + j + 1))).natDegree ≤ 3 :=
      (Polynomial.natDegree_le_of_dvd hmin_dvd hP_mon.ne_zero).trans
        Polynomial.natDegree_X_pow_sub_C.le
    let ιE : B1 →ₗ[B] E1 :=
      { toFun := fun y => ⟨y.1, hB1_E1 y.1 y.2⟩, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl }
    have _ : FiniteDimensional B E1 := IntermediateField.adjoin.finiteDimensional hiz
    have hinj : Function.Injective ιE := fun _ _ h =>
      Subtype.ext (congr_arg (fun z : E1 => z.1) h)
    have hfr_le : Module.finrank B B1 ≤ Module.finrank B E1 :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have hE1_fr : Module.finrank B E1 = (minpoly B (zeta3 (n + j + 1))).natDegree :=
      IntermediateField.adjoin.finrank hiz
    omega
  have hmin_eq : minpoly B (zeta3 (n + j + 1)) = P := by
    obtain ⟨Q, hQ⟩ := hmin_dvd
    have hmm : (minpoly B (zeta3 (n + j + 1))).Monic := minpoly.monic hiz
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ; exact hP_mon.ne_zero hQ
    have hQd : Q.natDegree = 0 := by
      have := Polynomial.natDegree_mul hmm.ne_zero hQ0
      rw [← hQ, hmin_deg, Polynomial.natDegree_X_pow_sub_C] at this; omega
    have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQd
    have hlc := congr_arg Polynomial.leadingCoeff hQ
    rw [hQc, Polynomial.leadingCoeff_mul, hmm.leadingCoeff, hP_mon.leadingCoeff,
      Polynomial.leadingCoeff_C, one_mul] at hlc
    rw [hQ, hQc, ← hlc, Polynomial.C_1, mul_one]
  obtain ⟨g0, hg0⟩ := extend_algHom_to_G3 σ
  let pb : PowerBasis B E1 := IntermediateField.adjoin.powerBasis hiz
  have hroot : Polynomial.eval₂ σ.toRingHom (zeta3 (n + j + 1) ^ (1 + 3 ^ n))
      (minpoly B pb.gen) = 0 := by
    rw [minpoly_adjoin_gen hiz, hmin_eq]
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    rw [← pow_mul, mul_comm _ 3, pow_mul, zeta3_cube]
    change zeta3 (n + j) ^ (1 + 3 ^ n) - σ zB = 0
    rw [hσz, sub_self]
  let g0inv_w : AlgCl3 := g0.symm (zeta3 (n + j + 1) ^ (1 + 3 ^ n))
  have hae_w : Polynomial.aeval g0inv_w (minpoly B pb.gen) = 0 := by
    have hev : (g0 : AlgCl3 →+* AlgCl3) (Polynomial.aeval g0inv_w (minpoly B pb.gen)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp : (g0 : AlgCl3 →+* AlgCl3).comp (algebraMap B AlgCl3) = σ.toRingHom := by
        ext b; exact hg0 b
      have hgw : (g0 : AlgCl3 →+* AlgCl3) g0inv_w = zeta3 (n + j + 1) ^ (1 + 3 ^ n) :=
        g0.apply_symm_apply _
      rw [hcomp, hgw]; exact hroot
    exact (map_eq_zero_iff g0 g0.injective).mp hev
  let liftE : E1 →ₐ[B] AlgCl3 := pb.lift g0inv_w hae_w
  let τ : B1 →ₐ[ℚ_[3]] AlgCl3 := {
    toFun := fun y => g0 (liftE ⟨y.1, hB1_E1 y.1 y.2⟩)
    map_one' := by
      have h1 : (⟨(1 : B1).1, hB1_E1 _ (1 : B1).2⟩ : E1) = 1 := rfl
      rw [h1, map_one, map_one]
    map_mul' := fun y₁ y₂ => by
      have hm : (⟨(y₁ * y₂).1, hB1_E1 _ (y₁ * y₂).2⟩ : E1) =
          ⟨y₁.1, hB1_E1 y₁.1 y₁.2⟩ * ⟨y₂.1, hB1_E1 y₂.1 y₂.2⟩ := rfl
      rw [hm, map_mul, map_mul]
    map_zero' := by
      have h0 : (⟨(0 : B1).1, hB1_E1 _ (0 : B1).2⟩ : E1) = 0 := rfl
      rw [h0, map_zero, map_zero]
    map_add' := fun y₁ y₂ => by
      have ha : (⟨(y₁ + y₂).1, hB1_E1 _ (y₁ + y₂).2⟩ : E1) =
          ⟨y₁.1, hB1_E1 y₁.1 y₁.2⟩ + ⟨y₂.1, hB1_E1 y₂.1 y₂.2⟩ := rfl
      rw [ha, map_add, map_add]
    commutes' := fun q => by
      have hq : (⟨(algebraMap ℚ_[3] B1 q : AlgCl3), hB1_E1 _ (B1.algebraMap_mem q)⟩ : E1) =
          algebraMap B E1 (algebraMap ℚ_[3] B q) := rfl
      rw [hq, liftE.commutes]; exact (hg0 (algebraMap ℚ_[3] B q)).trans (σ.commutes q) }
  refine ⟨τ, fun x => ?_, ?_⟩
  · have hx : (⟨x.1, hB1_E1 x.1 (hBB1 x.2)⟩ : E1) = algebraMap B E1 x := rfl
    show g0 (liftE ⟨x.1, hB1_E1 x.1 (hBB1 x.2)⟩) = σ x
    rw [hx, liftE.commutes]; exact hg0 x
  · have hz : (⟨zeta3 (n + j + 1), hB1_E1 _ hzB1⟩ : E1) = pb.gen := rfl
    show g0 (liftE ⟨zeta3 (n + j + 1), hB1_E1 _ hzB1⟩) = _
    rw [hz, pb.lift_gen]; exact g0.apply_symm_apply _

/-- Joint Galois automorphism fixing any finite extension `F / ℚ_3` and `Kcyc n` with
`chi3 ⊥ g = 1 + 3 ^ n` (for some `n ≥ m + 1`). -/
lemma exists_gal_fix_and_chi3 (F : IntermediateField ℚ_[3] AlgCl3)
    [FiniteDimensional ℚ_[3] F] (m : ℕ) :
    ∃ (n : ℕ) (g : G3), m + 1 ≤ n ∧ (∀ y ∈ F, g y = y) ∧
      (∀ y ∈ Kcyc n, g y = y) ∧ (chi3 ⊥ g : ℤ_[3]) = 1 + (3 : ℤ_[3]) ^ n := by
  let Fn : ℕ → IntermediateField ℚ_[3] AlgCl3 := fun k =>
    IntermediateField.adjoin F ({zeta3 (k + 1)} : Set AlgCl3) |>.restrictScalars ℚ_[3]
  have hF_le : ∀ k, F ≤ Fn k := fun k y hy =>
    (IntermediateField.adjoin F ({zeta3 (k + 1)} : Set AlgCl3)).algebraMap_mem ⟨y, hy⟩
  have hz_mem : ∀ k, zeta3 (k + 1) ∈ Fn k := fun k =>
    IntermediateField.mem_adjoin_simple_self F (zeta3 (k + 1))
  have hK_le : ∀ k, Kcyc (k + 1) ≤ Fn k := fun k => by
    rw [Kcyc, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact hz_mem k
  have hFn_mono : ∀ k, Fn k ≤ Fn (k + 1) := fun k y hy => by
    have hle : IntermediateField.adjoin F ({zeta3 (k + 1)} : Set AlgCl3) ≤
        IntermediateField.adjoin F ({zeta3 (k + 2)} : Set AlgCl3) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, ← zeta3_cube (k + 1)]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self F (zeta3 (k + 2))) 3
    exact hle hy
  have hFn_fd : ∀ k, FiniteDimensional ℚ_[3] (Fn k) := fun k => by
    have _ : FiniteDimensional F (IntermediateField.adjoin F ({zeta3 (k + 1)} : Set AlgCl3)) :=
      IntermediateField.adjoin.finiteDimensional
        (IsIntegral.tower_top (R := ℚ_[3]) (isIntegral_zeta3 (k + 1)))
    let _ : Algebra F (Fn k) := (IntermediateField.inclusion (hF_le k)).toAlgebra
    have _ : IsScalarTower ℚ_[3] F (Fn k) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have _ : FiniteDimensional F (Fn k) :=
      ‹FiniteDimensional F (IntermediateField.adjoin F ({zeta3 (k + 1)} : Set AlgCl3))›
    exact Module.Finite.trans F (Fn k)
  have hdvd_fr : ∀ k, 2 * 3 ^ k ∣ @Module.finrank ℚ_[3] (Fn k) _ _ _ := fun k => by
    let _ : Algebra (Kcyc (k + 1)) (Fn k) := (IntermediateField.inclusion (hK_le k)).toAlgebra
    have _ : IsScalarTower ℚ_[3] (Kcyc (k + 1)) (Fn k) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have _ := hFn_fd k
    have hm := Module.finrank_mul_finrank ℚ_[3] (Kcyc (k + 1)) (Fn k)
    rw [finrank_Kcyc_succ k] at hm
    exact ⟨_, hm.symm⟩
  have hstep_le : ∀ k,
      @Module.finrank ℚ_[3] (Fn (k + 1)) _ _ _ ≤
        3 * @Module.finrank ℚ_[3] (Fn k) _ _ _ := fun k => by
    let _ : Algebra (Fn k) (Fn (k + 1)) := (IntermediateField.inclusion (hFn_mono k)).toAlgebra
    have _ : IsScalarTower ℚ_[3] (Fn k) (Fn (k + 1)) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have _ := hFn_fd k
    have _ := hFn_fd (k + 1)
    have hm := Module.finrank_mul_finrank ℚ_[3] (Fn k) (Fn (k + 1))
    let E1 : IntermediateField (Fn k) AlgCl3 :=
      IntermediateField.adjoin (Fn k) ({zeta3 (k + 2)} : Set AlgCl3)
    have hFn1_le : ∀ y ∈ Fn (k + 1), y ∈ E1 := fun y hy => by
      have hF_E1 : ∀ u ∈ F, u ∈ E1 := fun u hu => E1.algebraMap_mem ⟨u, hF_le k hu⟩
      let E1F : IntermediateField F AlgCl3 := {
        E1.toSubfield with
        algebraMap_mem' := fun u => hF_E1 u.1 u.2 }
      have hle : IntermediateField.adjoin F ({zeta3 (k + 2)} : Set AlgCl3) ≤ E1F := by
        rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact IntermediateField.mem_adjoin_simple_self (Fn k) (zeta3 (k + 2))
      exact hle hy
    let ιE : Fn (k + 1) →ₗ[Fn k] E1 := {
      toFun := fun y => ⟨y.1, hFn1_le y.1 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ιE := fun _ _ h =>
      Subtype.ext (congr_arg (fun z : E1 => z.1) h)
    let P : Polynomial (Fn k) :=
      Polynomial.X ^ 3 - Polynomial.C ⟨zeta3 (k + 1), hz_mem k⟩
    have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
    have hP_ae : Polynomial.aeval (zeta3 (k + 2)) P = 0 := by
      simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change zeta3 (k + 2) ^ 3 - zeta3 (k + 1) = 0
      rw [zeta3_cube, sub_self]
    have hiz : IsIntegral (Fn k) (zeta3 (k + 2)) := ⟨P, hP_mon, hP_ae⟩
    have _ : FiniteDimensional (Fn k) E1 := IntermediateField.adjoin.finiteDimensional hiz
    have hE1_le : Module.finrank (Fn k) E1 ≤ 3 := by
      rw [IntermediateField.adjoin.finrank hiz]
      calc (minpoly (Fn k) (zeta3 (k + 2))).natDegree
          ≤ P.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hP_ae) hP_mon.ne_zero
        _ = 3 := Polynomial.natDegree_X_pow_sub_C
    have hfr_le : Module.finrank (Fn k) (Fn (k + 1)) ≤ 3 :=
      (LinearMap.finrank_le_finrank_of_injective hinj).trans hE1_le
    rw [← hm, mul_comm]; exact Nat.mul_le_mul_right _ hfr_le
  let qf : ℕ → ℕ := fun k => @Module.finrank ℚ_[3] (Fn k) _ _ _ / (2 * 3 ^ k)
  have hqf_eq : ∀ k a, @Module.finrank ℚ_[3] (Fn k) _ _ _ = 2 * 3 ^ k * a → qf k = a :=
    fun k a ha => by
      have hp : 0 < 2 * 3 ^ k := by positivity
      change @Module.finrank ℚ_[3] (Fn k) _ _ _ / (2 * 3 ^ k) = a
      rw [ha, Nat.mul_div_cancel_left a hp]
  have hqf_anti : ∀ k, qf (k + 1) ≤ qf k := fun k => by
    obtain ⟨a, ha⟩ := hdvd_fr k
    obtain ⟨b, hb⟩ := hdvd_fr (k + 1)
    have h1 : qf k = a := hqf_eq k a ha
    have h2 : qf (k + 1) = b := hqf_eq (k + 1) b hb
    have hle := hstep_le k
    rw [ha, hb, pow_succ] at hle
    have hpos : 0 < 2 * 3 ^ k := by positivity
    rw [h1, h2]; nlinarith
  have hqf_pos : ∀ k, 0 < qf k := fun k => by
    obtain ⟨a, ha⟩ := hdvd_fr k
    have _ := hFn_fd k
    have hfp : 0 < Module.finrank ℚ_[3] (Fn k) := Module.finrank_pos
    rw [hqf_eq k a ha]
    rcases eq_or_ne a 0 with rfl | ha0
    · simp at ha; omega
    · omega
  have hex_stab : ∃ k₀ : ℕ, m ≤ k₀ ∧ ∀ k ≥ k₀, qf (k + 1) = qf k := by
    have haux : ∀ (r k₀ : ℕ), qf k₀ ≤ r → ∃ k₁ ≥ k₀, ∀ k ≥ k₁, qf (k + 1) = qf k := by
      intro r
      induction r with
      | zero => intro k₀ hk₀; have := hqf_pos k₀; omega
      | succ r ihr =>
        intro k₀ hk₀
        by_cases hall : ∀ k ≥ k₀, qf (k + 1) = qf k
        · exact ⟨k₀, le_rfl, hall⟩
        · push Not at hall
          obtain ⟨k', hk', hne⟩ := hall
          have hanti : qf k' ≤ qf k₀ := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
            clear hk' hne hk₀
            induction d with
            | zero => exact le_rfl
            | succ d ihd => exact (hqf_anti (k₀ + d)).trans ihd
          have hlt : qf (k' + 1) ≤ r := by have := hqf_anti k'; omega
          obtain ⟨k₁, hk₁, hst⟩ := ihr (k' + 1) hlt
          exact ⟨k₁, by omega, hst⟩
    exact haux (qf m) m le_rfl
  obtain ⟨k₀, hk₀m, hstab⟩ := hex_stab
  set n := k₀ + 1
  have hfr_step : ∀ j : ℕ,
      @Module.finrank ℚ_[3] (Fn (k₀ + j + 1)) _ _ _ =
        3 * @Module.finrank ℚ_[3] (Fn (k₀ + j)) _ _ _ := fun j => by
    obtain ⟨a, ha⟩ := hdvd_fr (k₀ + j)
    obtain ⟨b, hb⟩ := hdvd_fr (k₀ + j + 1)
    have hqa : qf (k₀ + j) = a := hqf_eq (k₀ + j) a ha
    have hqb : qf (k₀ + j + 1) = b := hqf_eq (k₀ + j + 1) b hb
    have hab : b = a := by rw [← hqa, ← hqb]; exact hstab (k₀ + j) (by omega)
    rw [ha, hb, hab, pow_succ]; ring
  have hstep_ext : ∀ (j : ℕ) (σ : Fn (k₀ + j) →ₐ[ℚ_[3]] AlgCl3),
      σ ⟨zeta3 (n + j), by simpa [n, add_right_comm, add_assoc] using hz_mem (k₀ + j)⟩ =
        zeta3 (n + j) ^ (1 + 3 ^ n) →
      ∃ τ : Fn (k₀ + j + 1) →ₐ[ℚ_[3]] AlgCl3,
        (∀ x : Fn (k₀ + j), τ ⟨x.1, hFn_mono (k₀ + j) x.2⟩ = σ x) ∧
        τ ⟨zeta3 (n + j + 1), by
          simpa [n, add_right_comm, add_assoc] using hz_mem (k₀ + j + 1)⟩ =
          zeta3 (n + j + 1) ^ (1 + 3 ^ n) := by
    intro j σ hσz
    have _ := hFn_fd (k₀ + j)
    have _ := hFn_fd (k₀ + j + 1)
    refine exists_gal_fix_kummer_step (hFn_mono (k₀ + j)) (hfr_step j)
      (by simpa [n, add_right_comm, add_assoc] using hz_mem (k₀ + j))
      (by simpa [n, add_right_comm, add_assoc] using hz_mem (k₀ + j + 1))
      (fun E hzE y hy => ?_) σ hσz
    let EF : IntermediateField F AlgCl3 :=
      { E.toSubfield with algebraMap_mem' := fun u => E.algebraMap_mem ⟨u.1, hF_le (k₀ + j) u.2⟩ }
    have hle : IntermediateField.adjoin F ({zeta3 (k₀ + j + 2)} : Set AlgCl3) ≤ EF := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff,
        show k₀ + j + 2 = n + j + 1 by omega]
      exact hzE
    exact hle hy
  let σseq : ∀ j : ℕ, {σ : Fn (k₀ + j) →ₐ[ℚ_[3]] AlgCl3 //
      σ ⟨zeta3 (n + j), by simpa [n, add_right_comm, add_assoc] using hz_mem (k₀ + j)⟩ =
        zeta3 (n + j) ^ (1 + 3 ^ n)} :=
    Nat.rec
      ⟨(Fn (k₀ + 0)).val, by
        change zeta3 (n + 0) = zeta3 (n + 0) ^ (1 + 3 ^ n)
        simp only [add_zero, pow_add, pow_one, zeta3_pow_eq_one, mul_one]⟩
      fun j prev =>
        let h := hstep_ext j prev.1 prev.2
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  have hσ_step : ∀ j (x : Fn (k₀ + j)),
      (σseq (j + 1)).1 ⟨x.1, hFn_mono (k₀ + j) x.2⟩ = (σseq j).1 x :=
    fun j x => (Classical.choose_spec (hstep_ext j (σseq j).1 (σseq j).2)).1 x
  have hFn_add : ∀ i d : ℕ, Fn (k₀ + i) ≤ Fn (k₀ + (i + d)) := fun i d => by
    induction d with
    | zero => exact le_rfl
    | succ d ihd =>
      exact ihd.trans (by
        have h1 : k₀ + (i + (d + 1)) = k₀ + (i + d) + 1 := by omega
        rw [h1]; exact hFn_mono (k₀ + (i + d)))
  have hFn_le : ∀ {i j : ℕ}, i ≤ j → Fn (k₀ + i) ≤ Fn (k₀ + j) := fun {i j} hij => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hFn_add i d
  have hσ_add : ∀ (i d : ℕ) (x : Fn (k₀ + i)),
      (σseq (i + d)).1 ⟨x.1, hFn_add i d x.2⟩ = (σseq i).1 x := fun i d x => by
    induction d with
    | zero => rfl
    | succ d ihd =>
      rw [← ihd]
      exact hσ_step (i + d) ⟨x.1, hFn_add i d x.2⟩
  have hσ_compat : ∀ {i j : ℕ} (hij : i ≤ j) (x : Fn (k₀ + i)),
      (σseq j).1 ⟨x.1, hFn_le hij x.2⟩ = (σseq i).1 x := by
    intro i j hij x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hσ_add i d x
  let Finf : IntermediateField ℚ_[3] AlgCl3 := {
    carrier := {y | ∃ j : ℕ, y ∈ Fn (k₀ + j)}
    add_mem' := by
      rintro x y ⟨i, hx⟩ ⟨j, hy⟩
      exact ⟨max i j, add_mem (hFn_le (le_max_left i j) hx) (hFn_le (le_max_right i j) hy)⟩
    zero_mem' := ⟨0, zero_mem _⟩
    mul_mem' := by
      rintro x y ⟨i, hx⟩ ⟨j, hy⟩
      exact ⟨max i j, mul_mem (hFn_le (le_max_left i j) hx) (hFn_le (le_max_right i j) hy)⟩
    one_mem' := ⟨0, one_mem _⟩
    inv_mem' := by rintro x ⟨i, hx⟩; exact ⟨i, inv_mem hx⟩
    algebraMap_mem' := fun q => ⟨0, (Fn (k₀ + 0)).algebraMap_mem q⟩ }
  let σfn : ∀ (y : AlgCl3), (∃ j : ℕ, y ∈ Fn (k₀ + j)) → AlgCl3 :=
    fun y hy => (σseq (Classical.choose hy)).1 ⟨y, Classical.choose_spec hy⟩
  have hσ_wd : ∀ (y : AlgCl3) (hy : ∃ j : ℕ, y ∈ Fn (k₀ + j)) (j : ℕ) (hj : y ∈ Fn (k₀ + j)),
      (σseq j).1 ⟨y, hj⟩ = σfn y hy := fun y hy j hj => by
    rcases le_total (Classical.choose hy) j with hij | hji
    · exact hσ_compat hij ⟨y, Classical.choose_spec hy⟩
    · exact (hσ_compat hji ⟨y, hj⟩).symm
  let σinf : Finf →ₐ[ℚ_[3]] AlgCl3 := {
    toFun := fun y => σfn y.1 y.2
    map_one' := (hσ_wd 1 (1 : Finf).2 0 (one_mem _)).symm.trans (map_one _)
    map_mul' := fun x y => by
      set j := max (Classical.choose x.2) (Classical.choose y.2)
      have hxj : x.1 ∈ Fn (k₀ + j) := hFn_le (le_max_left _ _) (Classical.choose_spec x.2)
      have hyj : y.1 ∈ Fn (k₀ + j) := hFn_le (le_max_right _ _) (Classical.choose_spec y.2)
      have hmul : (σseq j).1 ⟨x.1 * y.1, mul_mem hxj hyj⟩ =
          (σseq j).1 ⟨x.1, hxj⟩ * (σseq j).1 ⟨y.1, hyj⟩ :=
        map_mul (σseq j).1 ⟨x.1, hxj⟩ ⟨y.1, hyj⟩
      exact (hσ_wd (x.1 * y.1) (x * y).2 j (mul_mem hxj hyj)).symm.trans
        (hmul.trans (congr_arg₂ (· * ·) (hσ_wd x.1 x.2 j hxj) (hσ_wd y.1 y.2 j hyj)))
    map_zero' := (hσ_wd 0 (0 : Finf).2 0 (zero_mem _)).symm.trans (map_zero _)
    map_add' := fun x y => by
      set j := max (Classical.choose x.2) (Classical.choose y.2)
      have hxj : x.1 ∈ Fn (k₀ + j) := hFn_le (le_max_left _ _) (Classical.choose_spec x.2)
      have hyj : y.1 ∈ Fn (k₀ + j) := hFn_le (le_max_right _ _) (Classical.choose_spec y.2)
      have hadd : (σseq j).1 ⟨x.1 + y.1, add_mem hxj hyj⟩ =
          (σseq j).1 ⟨x.1, hxj⟩ + (σseq j).1 ⟨y.1, hyj⟩ :=
        map_add (σseq j).1 ⟨x.1, hxj⟩ ⟨y.1, hyj⟩
      exact (hσ_wd (x.1 + y.1) (x + y).2 j (add_mem hxj hyj)).symm.trans
        (hadd.trans (congr_arg₂ (· + ·) (hσ_wd x.1 x.2 j hxj) (hσ_wd y.1 y.2 j hyj)))
    commutes' := fun q =>
      (hσ_wd _ (Finf.algebraMap_mem q) 0 ((Fn (k₀ + 0)).algebraMap_mem q)).symm.trans
        ((σseq 0).1.commutes q) }
  obtain ⟨g, hg⟩ := extend_algHom_to_G3 σinf
  have hg_at : ∀ (j : ℕ) (y : AlgCl3) (hy : y ∈ Fn (k₀ + j)),
      g y = (σseq j).1 ⟨y, hy⟩ := fun j y hy =>
    (hg ⟨y, ⟨j, hy⟩⟩).trans (hσ_wd y ⟨j, hy⟩ j hy).symm
  refine ⟨n, g, by omega, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · exact hg_at 0 y (by simpa using hF_le k₀ hy)
  · exact hg_at 0 y (by simpa [n] using hK_le k₀ hy)
  · refine PadicInt.ext_of_toZModPow.mp fun N => ?_
    rw [toZModPow_chi3]
    rcases le_or_gt n N with hnN | hNn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnN
      have hgz : g (zeta3 (n + j)) = zeta3 (n + j) ^ (1 + 3 ^ n) :=
        (hg_at j (zeta3 (n + j)) (by
          simpa [n, add_right_comm, add_assoc] using hz_mem (k₀ + j))).trans (σseq j).2
      rw [map_add, map_one, map_pow, map_ofNat]
      have : (chi3ModNat g (n + j) : ZMod (3 ^ (n + j))) =
          ((1 + 3 ^ n : ℕ) : ZMod (3 ^ (n + j))) := by
        rw [← zeta3_pow_eq_iff, ← chi3ModNat_spec, hgz]
      simpa using this
    · have hgz : g (zeta3 N) = zeta3 N :=
        hg_at 0 (zeta3 N) (by
          have : zeta3 N ∈ Kcyc n := Kcyc_mono hNn.le (IntermediateField.mem_adjoin_simple_self _ _)
          simpa [n] using hK_le k₀ this)
      have h3N : ((3 : ZMod (3 ^ N)) ^ n) = 0 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hNn.le
        have h3pow0 : (3 : ZMod (3 ^ N)) ^ N = 0 := by
          rw [show (3 : ZMod (3 ^ N)) ^ N = ((3 ^ N : ℕ) : ZMod (3 ^ N)) by
            rw [Nat.cast_pow, Nat.cast_ofNat]]
          exact ZMod.natCast_self (3 ^ N)
        rw [hd, pow_add, h3pow0, zero_mul]
      rw [map_add, map_one, map_pow, map_ofNat, h3N, add_zero, ← Nat.cast_one,
        ← zeta3_pow_eq_iff, pow_one, ← chi3ModNat_spec, hgz]

/-! ### Part 2C: `padicLogOne 3 (1 + 3^n)` and Sen weight evaluation on `ρ_{t_n}` vs `ρ_3` -/

lemma ultrametric_summable_of_tendsto_zero {α : Type*} [NormedAddCommGroup α]
    [IsUltrametricDist α] [CompleteSpace α] {f : ℕ → α}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) : Summable f := by
  refine summable_iff_cauchySeq_finset.mpr (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  rw [Metric.tendsto_atTop] at hf
  obtain ⟨N, hN⟩ := hf ε hε
  have hsum_lt : ∀ s : Finset ℕ, (∀ k ∈ s, N ≤ k) → ‖∑ k ∈ s, f k‖ < ε := by
    intro s
    refine Finset.induction_on s (fun _ => by simpa using hε) fun a s has ih hs => ?_
    rw [Finset.sum_insert has]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · simpa [dist_zero_right] using hN a (hs a (Finset.mem_insert_self a s))
    · exact ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
  refine ⟨Finset.range N, fun s hs t ht => ?_⟩
  rw [dist_eq_norm]
  have hsub : ∑ k ∈ s, f k - ∑ k ∈ t, f k =
      ∑ k ∈ s \ Finset.range N, f k - ∑ k ∈ t \ Finset.range N, f k := by
    rw [← Finset.sum_sdiff hs, ← Finset.sum_sdiff ht, add_sub_add_right_eq_sub]
  rw [hsub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · exact hsum_lt _ fun k hk => by
      have := (Finset.mem_sdiff.mp hk).2; rw [Finset.mem_range] at this; omega
  · rw [norm_neg]
    exact hsum_lt _ fun k hk => by
      have := (Finset.mem_sdiff.mp hk).2; rw [Finset.mem_range] at this; omega

lemma norm_padicLogOne_one_add_pow {n : ℕ} (hn : 1 ≤ n) :
    ‖padicLogOne 3 (1 + (3 : ℤ_[3]) ^ n) - (3 : ℚ_[3]) ^ n‖ ≤
      (3 : ℝ) ^ (-(n : ℤ) - 1) := by
  let f : ℕ → ℚ_[3] := fun k =>
    (-1 : ℚ_[3]) ^ k * ((((1 + (3 : ℤ_[3]) ^ n - 1 : ℤ_[3]) : ℚ_[3])) ^ (k + 1)) /
      ((k + 1 : ℕ) : ℚ_[3])
  have hf_simp : ∀ k, f k = (-1 : ℚ_[3]) ^ k * ((3 : ℚ_[3]) ^ (n * (k + 1))) /
      ((k + 1 : ℕ) : ℚ_[3]) := fun k => by
    have hcoe : (((1 + (3 : ℤ_[3]) ^ n - 1 : ℤ_[3]) : ℚ_[3])) = (3 : ℚ_[3]) ^ n := by
      rw [add_sub_cancel_left]; push_cast; rfl
    simp only [f, hcoe, pow_mul]
  have hnorm3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p (p := 3)
  have hk_bound : ∀ k : ℕ, 1 ≤ k → ‖((k + 1 : ℕ) : ℚ_[3])⁻¹‖ ≤ (3 : ℝ) ^ (k / 2) := by
    intro k hk
    have hne : ((k + 1 : ℕ) : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [norm_inv]
    set v := padicValNat 3 (k + 1)
    have hdvd : 3 ^ v ∣ k + 1 := pow_padicValNat_dvd
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have hnd : ¬ 3 ∣ m := fun h3 => by
      have : 3 ^ (v + 1) ∣ k + 1 := by rw [hm, pow_succ]; exact Nat.mul_dvd_mul_left _ h3
      exact absurd (padicValNat_dvd_iff_le (by omega) |>.mp this) (by omega)
    have hnorm_k : ‖((k + 1 : ℕ) : ℚ_[3])‖ = ((3 : ℝ) ^ v)⁻¹ := by
      rw [hm, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Nat.cast_ofNat,
        hnorm3, inv_pow, norm_natCast_Qp_of_not_dvd hnd, mul_one]
    rw [hnorm_k, inv_inv]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have h3v_le : 3 ^ v ≤ k + 1 := Nat.le_of_dvd (by omega) ⟨m, hm⟩
    have h2v : ∀ u : ℕ, 2 * u + 1 ≤ 3 ^ u := fun u => by
      induction u with
      | zero => omega
      | succ u ihu => rw [pow_succ]; omega
    have := h2v v
    omega
  have hf_norm : ∀ k : ℕ, 1 ≤ k → ‖f k‖ ≤ (3 : ℝ) ^ (-(n : ℤ) - ((k + 1) / 2 : ℕ)) := by
    intro k hk
    have h3nk : ‖((3 : ℚ_[3]) ^ (n * (k + 1)))‖ = (3 : ℝ) ^ (-((n * (k + 1) : ℕ) : ℤ)) := by
      rw [norm_pow, hnorm3, inv_pow, ← zpow_natCast, ← zpow_neg]
    rw [hf_simp, div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, h3nk]
    refine (mul_le_mul_of_nonneg_left (hk_bound k hk) (by positivity)).trans ?_
    rw [← zpow_natCast (3 : ℝ) (k / 2), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have hge : n + k ≤ n * (k + 1) := by
      have : 1 * k ≤ n * k := Nat.mul_le_mul_right k hn
      linarith
    omega
  have hsumm : Summable f := by
    refine ultrametric_summable_of_tendsto_zero ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 : ℝ)⁻¹ < 1)
    refine ⟨2 * K + 1, fun k hk => ?_⟩
    rw [dist_zero_right]
    refine (hf_norm k (by omega)).trans_lt (lt_of_le_of_lt ?_ hK)
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have htsum : padicLogOne 3 (1 + (3 : ℤ_[3]) ^ n) - (3 : ℚ_[3]) ^ n = ∑' k : ℕ, f (k + 1) := by
    change (∑' k : ℕ, f k) - (3 : ℚ_[3]) ^ n = _
    rw [hsumm.tsum_eq_zero_add]
    have hf0 : f 0 = (3 : ℚ_[3]) ^ n := by simp [hf_simp]
    rw [hf0, add_sub_cancel_left]
  rw [htsum]
  have hshift : Summable (fun k => f (k + 1)) := hsumm.comp_injective Nat.succ_injective
  have hpartial : ∀ M : ℕ, ‖∑ k ∈ Finset.range M, f (k + 1)‖ ≤ (3 : ℝ) ^ (-(n : ℤ) - 1) := by
    intro M
    induction M with
    | zero => simp; positivity
    | succ M ihM =>
      rw [Finset.sum_range_succ]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ihM ?_)
      refine (hf_norm (M + 1) (by omega)).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hshift.hasSum.tendsto_sum_nat)
    (Filter.Eventually.of_forall hpartial)

lemma norm_padicLogOne_eq {n : ℕ} (hn : 1 ≤ n) :
    ‖padicLogOne 3 (1 + (3 : ℤ_[3]) ^ n)‖ = (3 : ℝ) ^ (-(n : ℤ)) := by
  set L := padicLogOne 3 (1 + (3 : ℤ_[3]) ^ n)
  have hdiff := norm_padicLogOne_one_add_pow hn
  have h3n : ‖((3 : ℚ_[3]) ^ n)‖ = (3 : ℝ) ^ (-(n : ℤ)) := by
    simpa using Padic.norm_p_zpow (p := 3) (n : ℤ)
  have hlt : ‖L - (3 : ℚ_[3]) ^ n‖ < ‖((3 : ℚ_[3]) ^ n)‖ := by
    rw [h3n]; exact hdiff.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  have hadd : L = (3 : ℚ_[3]) ^ n + (L - (3 : ℚ_[3]) ^ n) := by ring
  rw [hadd, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
    max_eq_left hlt.le, h3n]

/-- Diagonal `2 × 2` general linear matrix `diag(u, 1)`. -/
def diagGL {R : Type*} [CommRing R] (u : Rˣ) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.diagonal fun i => if i = 0 then (u : R) else 1
  inv := Matrix.diagonal fun i => if i = 0 then ((u⁻¹ : Rˣ) : R) else 1
  val_inv := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; by_cases h0 : i = 0 <;> simp [h0]
    · simp [hij]
  inv_val := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; by_cases h0 : i = 0 <;> simp [h0]
    · simp [hij]

def diagGLHom {R : Type*} [CommRing R] : Rˣ →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun := diagGL
  map_one' := by
    ext i j
    change (Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) R) i j = (1 : Matrix (Fin 2) (Fin 2) R) i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; by_cases h0 : i = 0 <;> simp [h0]
    · simp [hij]
  map_mul' u v := by
    ext i j
    change (Matrix.diagonal (fun k : Fin 2 => if k = 0 then ((u * v : Rˣ) : R) else 1) :
      Matrix (Fin 2) (Fin 2) R) i j =
      ((Matrix.diagonal (fun k : Fin 2 => if k = 0 then (u : R) else 1) *
        Matrix.diagonal (fun k : Fin 2 => if k = 0 then (v : R) else 1) :
        Matrix (Fin 2) (Fin 2) R)) i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases h0 : i = 0 <;> simp [h0]
    · simp [hij]

/-- Specialization `ρ_{t_n} = diag(ζ_{n+1}^{ell3 g}, 1)` over `Kcyc (n + 1)` has generalized
Hodge-Tate weights `{0, 0}`. -/
noncomputable def rhoFinUnit (n : ℕ) : G3 →* (Kcyc (n + 1))ˣ where
  toFun g :=
    let z : Kcyc (n + 1) := ⟨zeta3 (n + 1), IntermediateField.mem_adjoin_simple_self _ _⟩
    let hz : z ^ (3 ^ (n + 1)) = 1 := Subtype.ext (zeta3_pow_eq_one (n + 1))
    let zu : (Kcyc (n + 1))ˣ := Units.ofPowEqOne z (3 ^ (n + 1)) hz (by positivity)
    zu ^ PadicInt.appr (ell3Val g) (n + 1)
  map_one' := by
    ext
    simp only [ell3Val_one, Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, Units.val_one]
    change zeta3 (n + 1) ^ PadicInt.appr 0 (n + 1) = 1
    rw [← pow_zero (zeta3 (n + 1)), zeta3_pow_eq_iff, appr_cast_zmodPow, map_zero, Nat.cast_zero]
  map_mul' g₁ g₂ := by
    ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_ofPowEqOne]
    change zeta3 (n + 1) ^ PadicInt.appr (ell3Val (g₁ * g₂)) (n + 1) =
      zeta3 (n + 1) ^ PadicInt.appr (ell3Val g₁) (n + 1) *
        zeta3 (n + 1) ^ PadicInt.appr (ell3Val g₂) (n + 1)
    rw [← pow_add, zeta3_pow_eq_iff, Nat.cast_add, appr_cast_zmodPow, appr_cast_zmodPow,
      appr_cast_zmodPow, ell3Val_mul, map_add]

noncomputable def rhoFin (n : ℕ) : G3 →* Matrix.GeneralLinearGroup (Fin 2) (Kcyc (n + 1)) :=
  diagGLHom.comp (rhoFinUnit n)

lemma hasGHT_rhoFin (n : ℕ) :
    HasEqualGeneralizedHTWeights 3 (⊥ : IntermediateField ℚ_[3] AlgCl3)
      (Kcyc (n + 1)) (rhoFin n) 0 := by
  intro τ
  set L := baseField 3 (⊥ : IntermediateField ℚ_[3] AlgCl3) (Kcyc (n + 1)) τ
  set Linf := cyclotomicTower 3 L
  let v : Fin 2 → Fin 2 → Cp3 := fun j i => if i = j then 1 else 0
  let Θ : Matrix (Fin 2) (Fin 2) Linf := 0
  have hsem : ∀ g : Gal3 L, ∀ j i : Fin 2,
      semilinAct 3 ⊥ (Kcyc (n + 1)) (rhoFin n) τ g (v j) i =
        ((τ ((rhoFin n (restrictToBase 3 ⊥ (Kcyc (n + 1)) τ g)).1 i j) : AlgCl3) : Cp3) := by
    intro g j i
    simp only [semilinAct, v]
    rw [Finset.sum_eq_single j]
    · simp [cpMap_one]
    · intro b _ hbj; simp [hbj, cpMap_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hKinf_le : Kinf3 ≤ Linf := by
    rw [Kinf3, IntermediateField.adjoin_le_iff]
    exact fun z hz => IntermediateField.subset_adjoin ℚ_[3] _ (Or.inr hz)
  refine ⟨v, Θ, ?_, ?_, ?_, ?_, ?_⟩
  · simp [v]
  · intro g hgfix j
    funext i
    rw [hsem]
    have hg0_fix : ∀ z ∈ Kinf3, restrictToBase 3 ⊥ (Kcyc (n + 1)) τ g z = z :=
      fun z hz => hgfix z (hKinf_le hz)
    have he0 : ell3Val (restrictToBase 3 ⊥ (Kcyc (n + 1)) τ g) = 0 :=
      ell3_zero_of_fix_Kinf3 hg0_fix
    have hru : rhoFinUnit n (restrictToBase 3 ⊥ (Kcyc (n + 1)) τ g) = 1 := by
      ext
      change zeta3 (n + 1) ^ PadicInt.appr (ell3Val _) (n + 1) = 1
      rw [he0, ← pow_zero (zeta3 (n + 1)), zeta3_pow_eq_iff, appr_cast_zmodPow,
        map_zero, Nat.cast_zero]
    have hrf : rhoFin n (restrictToBase 3 ⊥ (Kcyc (n + 1)) τ g) = 1 := by
      simp [rhoFin, hru]
    rw [hrf]
    simp only [v, Units.val_one, Matrix.one_apply]
    split_ifs <;> simp
  · refine ⟨Set.univ, Filter.univ_mem, fun g _ j => ?_⟩
    set g0 := restrictToBase 3 ⊥ (Kcyc (n + 1)) τ g
    have hmem : ∀ i : Fin 2, τ ((rhoFin n g0).1 i j) ∈ Linf := fun i =>
      IntermediateField.subset_adjoin ℚ_[3] _
        (Or.inl ((le_sup_right : τ.fieldRange ≤ L) ⟨_, rfl⟩))
    refine ⟨⟨τ ((rhoFin n g0).1 0 j), hmem 0⟩, ⟨τ ((rhoFin n g0).1 1 j), hmem 1⟩, fun i => ?_⟩
    rw [hsem]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · change _ = _ * (1 : Cp3) + _ * (0 : Cp3); rw [mul_one, mul_zero, add_zero]
    · change _ = _ * (0 : Cp3) + _ * (1 : Cp3); rw [mul_zero, mul_one, zero_add]
  · intro χ hχ j ε hε
    have hχ_eq := isCyclotomicChar_unique L hχ
    subst hχ_eq
    have hV : {g : Gal3 L | g (zeta3 (n + 2)) = zeta3 (n + 2)} ∈ nhds (1 : Gal3 L) :=
      nhds_one_gal_has_fix (1 : Gal3 L) (n + 2)
    refine ⟨{g : Gal3 L | g (zeta3 (n + 2)) = zeta3 (n + 2)}, hV, fun g hg => ?_⟩
    change g (zeta3 (n + 2)) = zeta3 (n + 2) at hg
    set g0 := restrictToBase 3 ⊥ (Kcyc (n + 1)) τ g
    have hg0z : g0 (zeta3 (n + 2)) = zeta3 (n + 2) := hg
    have hmod : PadicInt.toZModPow (n + 2) (chi3 L g : ℤ_[3]) = 1 := by
      rw [toZModPow_chi3, ← Nat.cast_one, ← zeta3_pow_eq_iff, ← chi3ModNat_spec, hg, pow_one]
    have hlt1 : ‖(chi3 L g : ℤ_[3]) - 1‖ < 1 := by
      have h1 : PadicInt.toZModPow 1 (chi3 L g : ℤ_[3]) = 1 := by
        have hc := padic_cast_toZModPow (show 1 ≤ n + 2 by omega) (chi3 L g : ℤ_[3])
        rw [← hc, hmod, map_one]
      have hmem : (chi3 L g : ℤ_[3]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
        have hk1 : (chi3 L g : ℤ_[3]) - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
          rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self]
        rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p] at hk1
        exact hk1
      rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hmem
      exact hmem
    have hmod0 : PadicInt.toZModPow (n + 2) (chi3 ⊥ g0 : ℤ_[3]) = 1 := by
      rw [toZModPow_chi3, ← Nat.cast_one, ← zeta3_pow_eq_iff, ← chi3ModNat_spec, hg0z, pow_one]
    have hg0z1 : g0 (zeta3 1) = zeta3 1 := by
      have : zeta3 (n + 2) ^ (3 ^ (n + 1)) = zeta3 1 := by
        simpa [show n + 2 - 1 = n + 1 by omega] using zeta3_pow_sub (show 1 ≤ n + 2 by omega)
      rw [← this, map_pow, hg0z]
    have hc1 : PadicInt.toZModPow (n + 2) (chi1 g0 : ℤ_[3]) = 1 := by
      rwa [chi1_eq_chi3_of_fix_Kcyc1 hg0z1]
    have he0 : PadicInt.toZModPow (n + 1) (ell3Val g0) = 0 := by
      rw [toZModPow_ell3Val, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (ell3ModNat_lt g0 (n + 1)), Nat.zero_mod]
      refine four_pow_mod_inj (n + 1) (ell3ModNat_lt g0 (n + 1)) (by positivity) ?_
      rw [pow_zero, ell3ModNat_spec, hc1]
    have hru : rhoFinUnit n g0 = 1 := by
      ext
      change zeta3 (n + 1) ^ PadicInt.appr (ell3Val g0) (n + 1) = 1
      rw [← pow_zero (zeta3 (n + 1)), zeta3_pow_eq_iff, appr_cast_zmodPow, he0, Nat.cast_zero]
    have hrf : rhoFin n g0 = 1 := by simp [rhoFin, hru]
    refine ⟨hlt1, fun i => ?_⟩
    have hact : semilinAct 3 ⊥ (Kcyc (n + 1)) (rhoFin n) τ g (v j) i = v j i := by
      rw [hsem, hrf]; simp only [v, Units.val_one, Matrix.one_apply]; split_ifs <;> simp
    have hsen : senVecApply 3 L v Θ j i = 0 := by simp [senVecApply, Θ]
    rw [hact, hsen, sub_self, mul_zero, sub_zero, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg _)
  · simp [Θ, Matrix.charpoly_zero]

/-- Specialization `ρ_3 = diag(chi1 g, 1)` over `ℚ_3` (`⊥`) does NOT have generalized
Hodge-Tate weights `{0, 0}`! -/
noncomputable def rho3Unit : G3 →* (⊥ : IntermediateField ℚ_[3] AlgCl3)ˣ :=
  (Units.map (algebraMap ℚ_[3] (⊥ : IntermediateField ℚ_[3] AlgCl3)).toMonoidHom).comp
    ((Units.map (algebraMap ℤ_[3] ℚ_[3]).toMonoidHom).comp chi1)

noncomputable def rho3 :
    G3 →* Matrix.GeneralLinearGroup (Fin 2) (⊥ : IntermediateField ℚ_[3] AlgCl3) :=
  diagGLHom.comp rho3Unit

lemma charpoly_two_eq_X_sub_zero_sq_nilp {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 2) F}
    (h : M.charpoly = (Polynomial.X - Polynomial.C ((0 : ℤ) : F)) ^ 2) : M * M = 0 := by
  have hch := Matrix.aeval_self_charpoly M
  rw [Int.cast_zero, map_zero, sub_zero, sq] at h
  rw [h, map_mul, Polynomial.aeval_X] at hch
  exact hch

lemma sen_chi1_deriv_zero (z : Cp3)
    (hz_fix : ∀ g : G3, (∀ u ∈ Kinf3, g u = u) →
      UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z = z)
    (hz_der : ∀ ε : ℝ, 0 < ε → ∃ (F : IntermediateField ℚ_[3] AlgCl3),
      FiniteDimensional ℚ_[3] F ∧
      ∀ g : G3, (∀ y ∈ F, g y = y) →
        ‖(((chi1 g : ℤ_[3]) : ℚ_[3]) : Cp3) *
          UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z - z‖ ≤
          ε * ‖((padicLogOne 3 (chi3 ⊥ g : ℤ_[3]) : ℚ_[3]) : Cp3)‖) :
    z = 0 := by
  have htrace0 : ∀ m : ℕ, ∀ r : AlgCl3,
      (∀ (N : ℕ), m ≤ N → ∀ (a : AlgCl3) (ha : a ∈ Kcyc (N + 1)),
        ‖(r : Cp3) - (tateTraceStep m N ⟨a, ha⟩ : Cp3)‖ ≤ 3 * ‖z - (a : Cp3)‖) →
      r = 0 := by
    intro m r hr
    by_contra hr0
    have hrpos : 0 < ‖(r : Cp3)‖ := by
      rw [PadicComplex.norm_extends]; exact norm_pos_iff.mpr hr0
    set ε : ℝ := ‖(r : Cp3)‖ / 6
    obtain ⟨F, hFfd, hF⟩ := hz_der ε (by positivity)
    obtain ⟨n, g, hmn, hgF, hgKn, hgchi⟩ := @exists_gal_fix_and_chi3 F hFfd m
    have hg1 : g (zeta3 1) = zeta3 1 :=
      hgKn _ (Kcyc_mono (by omega) (IntermediateField.mem_adjoin_simple_self _ _))
    have hchi1_g : ((chi1 g : ℤ_[3]) : ℚ_[3]) = 1 + (3 : ℚ_[3]) ^ n := by
      rw [chi1_eq_chi3_of_fix_Kcyc1 hg1, hgchi]; push_cast; rfl
    have hlog_g : ‖((padicLogOne 3 (chi3 ⊥ g : ℤ_[3]) : ℚ_[3]) : Cp3)‖ =
        (3 : ℝ) ^ (-(n : ℤ)) := by
      rw [PadicComplex.norm_extends', hgchi, norm_padicLogOne_eq (by omega)]
    have hbd := hF g hgF
    rw [hchi1_g, hlog_g] at hbd
    have h3n_norm : ‖((3 : ℚ_[3]) ^ n)‖ = (3 : ℝ) ^ (-(n : ℤ)) := by
      simpa using Padic.norm_p_zpow (p := 3) (n : ℤ)
    have h3n_le1 : (3 : ℝ) ^ (-(n : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    set w : Cp3 := ((1 + (3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) *
      UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z - z
    have htr_w : ‖(((3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) * (r : Cp3)‖ ≤ 3 * ‖w‖ := by
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      obtain ⟨N₀, a, ha₀, hza⟩ := ax_sen_tate_Kinf3 z hz_fix
        (ε := δ / 12) (by positivity)
      set N := max m N₀
      have hN : m ≤ N := le_max_left m N₀
      have ha : a ∈ Kcyc (N + 1) := Kcyc_mono (by omega) ha₀
      have hga_mem : g a ∈ Kcyc (N + 1) := gal_mem_Kcyc g N ⟨a, ha⟩
      let b : Kcyc (N + 1) := (1 + (3 : ℚ_[3]) ^ n) • ⟨g a, hga_mem⟩ - ⟨a, ha⟩
      have htr_b : tateTraceStep m N b =
          algebraMap ℚ_[3] AlgCl3 ((3 : ℚ_[3]) ^ n) * tateTraceStep m N ⟨a, ha⟩ := by
        have hb_eq : b = (1 + (3 : ℚ_[3]) ^ n) • ⟨g a, hga_mem⟩ +
            (-1 : ℚ_[3]) • ⟨a, ha⟩ := by ext; simp [b, sub_eq_add_neg]
        rw [hb_eq, tateTraceStep_add, tateTraceStep_smul, tateTraceStep_smul,
          tateTraceStep_gal_inv hN g (fun u hu => hgKn u (Kcyc_mono hmn hu)) ⟨a, ha⟩]
        push_cast; ring
      have hdiff_r : ‖(((3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) * (r : Cp3) -
          (tateTraceStep m N b : Cp3)‖ ≤ 3 * ‖z - (a : Cp3)‖ := by
        have hfactor : (((3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) * (r : Cp3) -
            (tateTraceStep m N b : Cp3) =
            (((3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) *
              ((r : Cp3) - (tateTraceStep m N ⟨a, ha⟩ : Cp3)) := by
          rw [htr_b]; push_cast; ring
        rw [hfactor, norm_mul, PadicComplex.norm_extends', h3n_norm]
        exact (mul_le_of_le_one_left (norm_nonneg _) h3n_le1).trans (hr N hN a ha)
      have hnorm_b : ‖(tateTraceStep m N b : Cp3)‖ ≤ 3 * ‖(b : AlgCl3)‖ := by
        rw [PadicComplex.norm_extends]; exact tateTraceStep_norm_le hN b
      have hwb : ‖((b : AlgCl3) : Cp3) - w‖ ≤ ‖z - (a : Cp3)‖ := by
        have hb_coe : ((b : AlgCl3) : Cp3) - w =
            ((1 + (3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) *
              UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) ((a : Cp3) - z) +
              (z - (a : Cp3)) := by
          rw [cpMap_sub, cpMap_coe]
          have hbv : (b : AlgCl3) =
              algebraMap ℚ_[3] AlgCl3 (1 + (3 : ℚ_[3]) ^ n) * g a - a := by
            simp [b, Algebra.smul_def]
          rw [hbv]; simp only [w]; push_cast; ring
        rw [hb_coe]
        refine (ultrametric_cp _ _).trans (max_le ?_ le_rfl)
        rw [norm_mul, cpMap_norm, norm_sub_rev, PadicComplex.norm_extends']
        have h13 : ‖(1 + (3 : ℚ_[3]) ^ n : ℚ_[3])‖ ≤ 1 :=
          (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le (by simp) (h3n_norm.le.trans h3n_le1))
        exact mul_le_of_le_one_left (norm_nonneg _) h13
      have hb_le : ‖(b : AlgCl3)‖ ≤ max ‖w‖ ‖z - (a : Cp3)‖ := by
        rw [← PadicComplex.norm_extends 3 (b : AlgCl3)]
        have : ((b : AlgCl3) : Cp3) = w + (((b : AlgCl3) : Cp3) - w) := by ring
        rw [this]
        exact (ultrametric_cp _ _).trans (max_le_max le_rfl hwb)
      have htot : ‖(((3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) * (r : Cp3)‖ ≤
          max (3 * ‖z - (a : Cp3)‖) (3 * max ‖w‖ ‖z - (a : Cp3)‖) := by
        have hsp : (((3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) * (r : Cp3) =
            ((((3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) * (r : Cp3) - (tateTraceStep m N b : Cp3)) +
              (tateTraceStep m N b : Cp3) := by ring
        calc ‖(((3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) * (r : Cp3)‖
            = ‖((((3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) * (r : Cp3) - (tateTraceStep m N b : Cp3)) +
                (tateTraceStep m N b : Cp3)‖ := congr_arg norm hsp
          _ ≤ max ‖(((3 : ℚ_[3]) ^ n : ℚ_[3]) : Cp3) * (r : Cp3) - (tateTraceStep m N b : Cp3)‖
                ‖(tateTraceStep m N b : Cp3)‖ := ultrametric_cp _ _
          _ ≤ max (3 * ‖z - (a : Cp3)‖) (3 * max ‖w‖ ‖z - (a : Cp3)‖) :=
                max_le_max hdiff_r
                  (hnorm_b.trans (mul_le_mul_of_nonneg_left hb_le (by norm_num)))
      have hnn : 0 ≤ ‖w‖ := norm_nonneg w
      rcases le_total ‖w‖ ‖z - (a : Cp3)‖ with h1 | h1
      · rw [max_eq_right h1, max_self] at htot; linarith
      · rw [max_eq_left h1, max_eq_right (mul_le_mul_of_nonneg_left h1 (by norm_num))] at htot
        linarith
    rw [norm_mul, PadicComplex.norm_extends', h3n_norm] at htr_w
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
    have hcomb : (3 : ℝ) ^ (-(n : ℤ)) * ‖(r : Cp3)‖ ≤
        (3 * ε) * (3 : ℝ) ^ (-(n : ℤ)) :=
      htr_w.trans
        (by have := mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℝ) ≤ 3); linarith)
    have hr_le : ‖(r : Cp3)‖ ≤ 3 * ε := le_of_mul_le_mul_left (by linarith) hpos3
    simp only [ε] at hr_le
    linarith
  by_contra hz0
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨m, a, ha, hza⟩ := ax_sen_tate_Kinf3 z hz_fix (ε := ‖z‖ / 4) (by positivity)
  obtain ⟨r, _, hr⟩ := tateTrace_exists z hz_fix m
  have hr0 : r = 0 := htrace0 m r hr
  have hta := hr m le_rfl a ha
  rw [hr0, tateTraceStep_self le_rfl ha, PadicComplex.coe_zero, zero_sub, norm_neg] at hta
  have hz_le : ‖z‖ ≤ max ‖z - (a : Cp3)‖ ‖(a : Cp3)‖ := by
    calc ‖z‖ = ‖(z - (a : Cp3)) + (a : Cp3)‖ := congr_arg norm (by ring)
      _ ≤ max ‖z - (a : Cp3)‖ ‖(a : Cp3)‖ := ultrametric_cp _ _
  rcases le_total ‖z - (a : Cp3)‖ ‖(a : Cp3)‖ with h | h
  · rw [max_eq_right h] at hz_le; linarith
  · rw [max_eq_left h] at hz_le; linarith

lemma sen_lin_comb_step {v : Fin 2 → Fin 2 → Cp3} {t : Matrix (Fin 2) (Fin 2) Cp3}
    (hv_fix : ∀ (j : Fin 2) (g : G3), (∀ u ∈ Kinf3, g u = u) →
      UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (v j 0) = v j 0)
    (hd_step : ∀ (j : Fin 2) (δ : ℝ), 0 < δ →
      ∃ (F : IntermediateField ℚ_[3] AlgCl3), FiniteDimensional ℚ_[3] F ∧
        ∀ g : G3, (∀ y ∈ F, g y = y) →
          ‖(((chi1 g : ℤ_[3]) : ℚ_[3]) : Cp3) *
              UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (v j 0) - v j 0 -
            ((padicLogOne 3 (chi3 ⊥ g : ℤ_[3]) : ℚ_[3]) : Cp3) *
              (t 0 j * v 0 0 + t 1 j * v 1 0)‖ ≤
            δ * ‖((padicLogOne 3 (chi3 ⊥ g : ℤ_[3]) : ℚ_[3]) : Cp3)‖)
    {c₀ c₁ : AlgCl3} (hc₀ : c₀ ∈ Kinf3) (hc₁ : c₁ ∈ Kinf3)
    (hdz : (t 0 0 * (c₀ : Cp3) + t 0 1 * (c₁ : Cp3)) * v 0 0 +
      (t 1 0 * (c₀ : Cp3) + t 1 1 * (c₁ : Cp3)) * v 1 0 = 0) :
    (c₀ : Cp3) * v 0 0 + (c₁ : Cp3) * v 1 0 = 0 := by
  set z : Cp3 := (c₀ : Cp3) * v 0 0 + (c₁ : Cp3) * v 1 0
  refine sen_chi1_deriv_zero z (fun g hgf => ?_) (fun ε hε => ?_)
  · simp only [z, cpMap_add, cpMap_mul, cpMap_coe, hv_fix 0 g hgf, hv_fix 1 g hgf,
      hgf c₀ hc₀, hgf c₁ hc₁]
  · set B : ℝ := max 1 (max ‖(c₀ : Cp3)‖ ‖(c₁ : Cp3)‖)
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨F₀, hF₀, hd₀⟩ := hd_step 0 (ε / B) (div_pos hε hBpos)
    obtain ⟨F₁, hF₁, hd₁⟩ := hd_step 1 (ε / B) (div_pos hε hBpos)
    obtain ⟨m₀, hm₀⟩ := mem_Kinf3_exists_Kcyc c₀ hc₀
    obtain ⟨m₁, hm₁⟩ := mem_Kinf3_exists_Kcyc c₁ hc₁
    have hFa : FiniteDimensional ℚ_[3] (F₀ ⊔ F₁ : IntermediateField ℚ_[3] AlgCl3) :=
      @IntermediateField.finiteDimensional_sup _ _ _ _ _ F₀ F₁ hF₀ hF₁
    have hFb : FiniteDimensional ℚ_[3]
        (Kcyc (m₀ + 1) ⊔ Kcyc (m₁ + 1) : IntermediateField ℚ_[3] AlgCl3) :=
      IntermediateField.finiteDimensional_sup (Kcyc (m₀ + 1)) (Kcyc (m₁ + 1))
    let F : IntermediateField ℚ_[3] AlgCl3 := (F₀ ⊔ F₁) ⊔ (Kcyc (m₀ + 1) ⊔ Kcyc (m₁ + 1))
    have hFfd : FiniteDimensional ℚ_[3] F :=
      @IntermediateField.finiteDimensional_sup _ _ _ _ _ _ _ hFa hFb
    refine ⟨F, hFfd, fun g hg => ?_⟩
    have hb0 := hd₀ g fun y hy => hg y ((le_sup_left (b := F₁)).trans le_sup_left hy)
    have hb1 := hd₁ g fun y hy => hg y ((le_sup_right (a := F₀)).trans le_sup_left hy)
    have hgc₀ : g c₀ = c₀ := hg c₀ ((le_sup_left (b := Kcyc (m₁ + 1))).trans le_sup_right hm₀)
    have hgc₁ : g c₁ = c₁ := hg c₁ ((le_sup_right (a := Kcyc (m₀ + 1))).trans le_sup_right hm₁)
    set Lval : Cp3 := ((padicLogOne 3 (chi3 ⊥ g : ℤ_[3]) : ℚ_[3]) : Cp3)
    set χval : Cp3 := (((chi1 g : ℤ_[3]) : ℚ_[3]) : Cp3)
    have hmap_z : UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z =
        (c₀ : Cp3) * UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (v 0 0) +
          (c₁ : Cp3) * UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (v 1 0) := by
      simp only [z, cpMap_add, cpMap_mul, cpMap_coe, hgc₀, hgc₁]
    have h0 : Lval * ((c₀ : Cp3) * (t 0 0 * v 0 0 + t 1 0 * v 1 0) +
        (c₁ : Cp3) * (t 0 1 * v 0 0 + t 1 1 * v 1 0)) = 0 := by
      have heq : (c₀ : Cp3) * (t 0 0 * v 0 0 + t 1 0 * v 1 0) +
          (c₁ : Cp3) * (t 0 1 * v 0 0 + t 1 1 * v 1 0) =
          (t 0 0 * (c₀ : Cp3) + t 0 1 * (c₁ : Cp3)) * v 0 0 +
            (t 1 0 * (c₀ : Cp3) + t 1 1 * (c₁ : Cp3)) * v 1 0 := by ring
      rw [heq, hdz, mul_zero]
    have hexpr : χval * UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) z - z =
        (c₀ : Cp3) * (χval * UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (v 0 0) - v 0 0 -
          Lval * (t 0 0 * v 0 0 + t 1 0 * v 1 0)) +
        (c₁ : Cp3) * (χval * UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (v 1 0) - v 1 0 -
          Lval * (t 0 1 * v 0 0 + t 1 1 * v 1 0)) := by
      rw [hmap_z]; dsimp only [z]; linear_combination h0
    rw [hexpr]
    refine (ultrametric_cp _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      have hcB : ‖(c₀ : Cp3)‖ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      exact (mul_le_mul hcB hb0 (norm_nonneg _) hBpos.le).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ ε hBpos.ne'])
    · rw [norm_mul]
      have hcB : ‖(c₁ : Cp3)‖ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      exact (mul_le_mul hcB hb1 (norm_nonneg _) hBpos.le).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ ε hBpos.ne'])

lemma not_hasGHT_rho3 :
    ¬ HasEqualGeneralizedHTWeights 3 (⊥ : IntermediateField ℚ_[3] AlgCl3)
        (⊥ : IntermediateField ℚ_[3] AlgCl3) rho3 0 := by
  intro hght
  let τ0 : (⊥ : IntermediateField ℚ_[3] AlgCl3) →ₐ[ℚ_[3]] AlgCl3 :=
    (⊥ : IntermediateField ℚ_[3] AlgCl3).val
  obtain ⟨v, Θ, hdet, hfix, _, hderiv, hchar⟩ := hght τ0
  let L := baseField 3 (⊥ : IntermediateField ℚ_[3] AlgCl3)
    (⊥ : IntermediateField ℚ_[3] AlgCl3) τ0
  let Linf := cyclotomicTower 3 L
  have hL_bot : L = ⊥ := by
    change (⊥ : IntermediateField ℚ_[3] AlgCl3) ⊔ τ0.fieldRange = ⊥
    rw [bot_sup_eq]
    exact le_antisymm (by rintro _ ⟨⟨x, hx⟩, rfl⟩; exact hx) bot_le
  have hLinf_eq : Linf = Kinf3 := by
    change IntermediateField.adjoin ℚ_[3] ((L : Set AlgCl3) ∪ _) = Kinf3
    rw [hL_bot]
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_le_iff.mpr fun z hz =>
        IntermediateField.subset_adjoin ℚ_[3] _ (Or.inr hz))
    rintro z (hz | hz)
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz; exact Kinf3.algebraMap_mem q
    · exact IntermediateField.subset_adjoin ℚ_[3] _ hz
  have hmem_Kinf : ∀ x : AlgCl3, x ∈ Linf → x ∈ Kinf3 := fun x hx => hLinf_eq ▸ hx
  let galBtoL : G3 →* Gal3 L := {
    toFun := fun g => {
      g.toRingEquiv with
      commutes' := fun a => g.commutes ⟨a.1, hL_bot ▸ a.2⟩ }
    map_one' := AlgEquiv.ext fun _ => rfl
    map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  have hsem0 : ∀ (g : G3) (w : Fin 2 → Cp3),
      semilinAct 3 ⊥ ⊥ rho3 τ0 (galBtoL g) w 0 =
        (((chi1 g : ℤ_[3]) : ℚ_[3]) : Cp3) *
          UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (w 0) := fun g w => by
    have hrg : restrictToBase 3 ⊥ ⊥ τ0 (galBtoL g) = g := AlgEquiv.ext fun _ => rfl
    unfold semilinAct
    rw [hrg, Fin.sum_univ_two]
    have h00 : (τ0 ((rho3 g).1 0 0) : AlgCl3) =
        algebraMap ℚ_[3] AlgCl3 ((chi1 g : ℤ_[3]) : ℚ_[3]) := rfl
    have h01 : (τ0 ((rho3 g).1 0 1) : AlgCl3) = 0 := rfl
    have hfn : (galBtoL g : AlgCl3 → AlgCl3) = (g : AlgCl3 → AlgCl3) := rfl
    rw [h00, h01, hfn, PadicComplex.coe_zero, zero_mul, add_zero]
  have hchi_eq : ∀ g : G3, chi3 L (galBtoL g) = chi3 ⊥ g := fun g =>
    Units.ext (PadicInt.ext_of_toZModPow.mp fun n => by
      rw [toZModPow_chi3, toZModPow_chi3, ← zeta3_pow_eq_iff,
        ← chi3ModNat_spec, ← chi3ModNat_spec]; rfl)
  have hv_fix : ∀ (j : Fin 2) (g : G3), (∀ u ∈ Kinf3, g u = u) →
      UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (v j 0) = v j 0 := fun j g hgf => by
    have hact := congr_fun (hfix (galBtoL g) (fun z hz => hgf z (hmem_Kinf z hz)) j) 0
    rw [hsem0] at hact
    have h1 : g (zeta3 1) = zeta3 1 :=
      hgf _ (Kcyc_le_Kinf3 1 (IntermediateField.mem_adjoin_simple_self _ _))
    have hc1 : (chi1 g : ℤ_[3]) = 1 := by
      rw [chi1_eq_chi3_of_fix_Kcyc1 h1]
      refine PadicInt.ext_of_toZModPow.mp fun n => ?_
      rw [map_one, toZModPow_chi3, ← Nat.cast_one, ← zeta3_pow_eq_iff, ← chi3ModNat_spec,
        hgf _ (Kcyc_le_Kinf3 n (IntermediateField.mem_adjoin_simple_self _ _)), pow_one]
    have hcoe1 : (((1 : ℤ_[3]) : ℚ_[3]) : Cp3) = 1 := by
      rw [PadicInt.coe_one]; exact UniformSpace.Completion.coe_one _
    rwa [hc1, hcoe1, one_mul] at hact
  let t : Matrix (Fin 2) (Fin 2) Cp3 := fun r s => (((Θ r s : Linf) : AlgCl3) : Cp3)
  have hd_step : ∀ (j : Fin 2) (δ : ℝ), 0 < δ →
      ∃ (F : IntermediateField ℚ_[3] AlgCl3), FiniteDimensional ℚ_[3] F ∧
        ∀ g : G3, (∀ y ∈ F, g y = y) →
          ‖(((chi1 g : ℤ_[3]) : ℚ_[3]) : Cp3) *
              UniformSpace.Completion.map (g : AlgCl3 → AlgCl3) (v j 0) - v j 0 -
            ((padicLogOne 3 (chi3 ⊥ g : ℤ_[3]) : ℚ_[3]) : Cp3) *
              (t 0 j * v 0 0 + t 1 j * v 1 0)‖ ≤
            δ * ‖((padicLogOne 3 (chi3 ⊥ g : ℤ_[3]) : ℚ_[3]) : Cp3)‖ := fun j δ hδ => by
    obtain ⟨V, hV, hd⟩ := hderiv (chi3 L) (isCyclotomicChar_chi3 L) j δ hδ
    rw [krullTopology_mem_nhds_one_iff L AlgCl3] at hV
    obtain ⟨E, hEfd, hEV⟩ := hV
    let F : IntermediateField ℚ_[3] AlgCl3 := E.restrictScalars ℚ_[3]
    have hLfd : FiniteDimensional ℚ_[3] L := by rw [hL_bot]; infer_instance
    have hst : IsScalarTower ℚ_[3] L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hFfd : FiniteDimensional ℚ_[3] F :=
      @Module.Finite.trans ℚ_[3] L E _ _ _ _ _ _ hst hLfd hEfd
    refine ⟨F, hFfd, fun g hg => ?_⟩
    have hb := (hd (galBtoL g) (hEV fun y => hg y.1 y.2)).2 0
    rwa [hsem0, hchi_eq] at hb
  let ι : Linf →+* Cp3 :=
    (UniformSpace.Completion.coeRingHom (α := AlgCl3)).comp Linf.val.toRingHom
  have hnilp_L : Θ * Θ = 0 := charpoly_two_eq_X_sub_zero_sq_nilp hchar
  have h0j : ∀ j : Fin 2, t 0 0 * t 0 j + t 0 1 * t 1 j = 0 := fun j => by
    have h : Θ 0 0 * Θ 0 j + Θ 0 1 * Θ 1 j = 0 := by
      have h' := congr_fun (congr_fun hnilp_L 0) j
      rwa [Matrix.mul_apply, Fin.sum_univ_two] at h'
    have hm := congr_arg ι h
    rw [map_zero, map_add, map_mul, map_mul] at hm
    exact hm
  have h1j : ∀ j : Fin 2, t 1 0 * t 0 j + t 1 1 * t 1 j = 0 := fun j => by
    have h : Θ 1 0 * Θ 0 j + Θ 1 1 * Θ 1 j = 0 := by
      have h' := congr_fun (congr_fun hnilp_L 1) j
      rwa [Matrix.mul_apply, Fin.sum_univ_two] at h'
    have hm := congr_arg ι h
    rw [map_zero, map_add, map_mul, map_mul] at hm
    exact hm
  have hΘj : ∀ j : Fin 2, t 0 j * v 0 0 + t 1 j * v 1 0 = 0 := fun j =>
    sen_lin_comb_step (v := v) (t := t) hv_fix hd_step
      (hmem_Kinf _ (Θ 0 j).2) (hmem_Kinf _ (Θ 1 j).2)
      (by
        change (t 0 0 * t 0 j + t 0 1 * t 1 j) * v 0 0 +
          (t 1 0 * t 0 j + t 1 1 * t 1 j) * v 1 0 = 0
        rw [h0j j, h1j j, zero_mul, zero_add, zero_mul])
  have hc1 : ((1 : AlgCl3) : Cp3) = 1 := UniformSpace.Completion.coe_one _
  have hc0 : ((0 : AlgCl3) : Cp3) = 0 := PadicComplex.coe_zero 3
  have hv0 : v 0 0 = 0 := by
    have h := sen_lin_comb_step (v := v) (t := t) hv_fix hd_step Kinf3.one_mem Kinf3.zero_mem
      (by rw [hc1, hc0, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero]; exact hΘj 0)
    rwa [hc1, hc0, one_mul, zero_mul, add_zero] at h
  have hv1 : v 1 0 = 0 := by
    have h := sen_lin_comb_step (v := v) (t := t) hv_fix hd_step Kinf3.zero_mem Kinf3.one_mem
      (by rw [hc0, hc1, mul_zero, mul_one, zero_add, mul_zero, mul_one, zero_add]; exact hΘj 1)
    rwa [hc0, hc1, zero_mul, one_mul, zero_add] at h
  exact hdet (by rw [hv0, hv1]; ring)

/-! ### Part 3: Iwasawa power-series family `ρ_T` over `ℤ_3⟦T⟧` and specialization zero lemma -/

lemma local_ringHom_zmod3_unique {R : Type*} [CommRing R] [IsLocalRing R]
    (f g : R →+* ZMod 3) : f = g := by
  have hker : ∀ φ : R →+* ZMod 3, RingHom.ker φ = IsLocalRing.maximalIdeal R := fun φ => by
    have hsurj : Function.Surjective φ := fun y =>
      ⟨(y.val : R), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    exact IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hsurj)
  ext r
  set k : ℕ := (f r).val
  have hmem : r - (k : R) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [hker f, ← hker g, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hmem
  rw [hmem, ZMod.natCast_zmod_val]

lemma inv_three_pow_eq_zpow (n : ℕ) : ((3 : ℝ)⁻¹) ^ n = (3 : ℝ) ^ (-(n : ℤ)) := by
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]

lemma padicInt_dvd_three_pow_iff_norm {x : ℤ_[3]} {n : ℕ} :
    (3 : ℤ_[3]) ^ n ∣ x ↔ ‖x‖ ≤ (3 : ℝ) ^ (-(n : ℤ)) := by
  have h3p : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := PadicInt.norm_p (p := 3)
  have h3qp : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p (p := 3)
  have h3n : ‖((3 : ℤ_[3]) ^ n)‖ = (3 : ℝ) ^ (-(n : ℤ)) := by
    rw [norm_pow, h3p, inv_three_pow_eq_zpow]
  constructor
  · rintro ⟨q, rfl⟩
    rw [norm_mul, h3n]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)
  · intro hle
    have hq_le : ‖(x : ℚ_[3]) / ((3 : ℚ_[3]) ^ n)‖ ≤ 1 := by
      rw [norm_div, show ‖(x : ℚ_[3])‖ = ‖x‖ from rfl, norm_pow, h3qp, inv_three_pow_eq_zpow]
      exact (div_le_one (by positivity)).mpr hle
    refine ⟨⟨(x : ℚ_[3]) / ((3 : ℚ_[3]) ^ n), hq_le⟩, Subtype.ext ?_⟩
    change (x : ℚ_[3]) = ((3 : ℚ_[3]) ^ n) * ((x : ℚ_[3]) / ((3 : ℚ_[3]) ^ n))
    exact (mul_div_cancel₀ (x : ℚ_[3]) (pow_ne_zero n (by norm_num))).symm

noncomputable abbrev psCoeff (k : ℕ) (F : PowerSeries ℤ_[3]) : ℤ_[3] :=
  PowerSeries.coeff (R := ℤ_[3]) k F

lemma ps_mem_maximalIdeal (F : PowerSeries ℤ_[3]) :
    F ∈ IsLocalRing.maximalIdeal (PowerSeries ℤ_[3]) ↔
      (3 : ℤ_[3]) ∣ (PowerSeries.constantCoeff (R := ℤ_[3])) F := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  rfl

lemma ps_C_three_mem_max :
    PowerSeries.C (3 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal (PowerSeries ℤ_[3]) := by
  rw [ps_mem_maximalIdeal, PowerSeries.constantCoeff_C]

lemma ps_X_mem_max :
    (PowerSeries.X : PowerSeries ℤ_[3]) ∈ IsLocalRing.maximalIdeal (PowerSeries ℤ_[3]) := by
  rw [ps_mem_maximalIdeal, PowerSeries.constantCoeff_X]; exact dvd_zero 3

lemma ps_mem_max_pow_of_coeff {F : PowerSeries ℤ_[3]} {N : ℕ}
    (h : ∀ k < N, (3 : ℤ_[3]) ^ N ∣ psCoeff k F) :
    F ∈ IsLocalRing.maximalIdeal (PowerSeries ℤ_[3]) ^ N := by
  let G : PowerSeries ℤ_[3] := PowerSeries.mk fun j => psCoeff (j + N) F
  have hdecomp : F =
      (∑ k ∈ Finset.range N, PowerSeries.C (psCoeff k F) * PowerSeries.X ^ k) +
        PowerSeries.X ^ N * G := by
    ext m
    simp only [map_add, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have hsum : (∑ x ∈ Finset.range N, psCoeff x F * if m = x then 1 else 0) =
        if m ∈ Finset.range N then psCoeff m F else 0 := by
      have ht : ∀ x : ℕ, psCoeff x F * (if m = x then (1 : ℤ_[3]) else 0) =
          if x = m then psCoeff m F else 0 := fun x => by
        by_cases hmx : m = x
        · subst hmx; simp
        · rw [if_neg hmx, if_neg (Ne.symm hmx), mul_zero]
      rw [Finset.sum_congr rfl fun x _ => ht x, Finset.sum_ite_eq']
    rw [hsum]
    by_cases hm : m < N
    · rw [if_pos (Finset.mem_range.mpr hm), PowerSeries.coeff_X_pow_mul',
        if_neg (by omega), add_zero]
    · rw [if_neg (by simpa only [Finset.mem_range] using hm), zero_add,
        PowerSeries.coeff_X_pow_mul', if_pos (by omega),
        PowerSeries.coeff_mk, Nat.sub_add_cancel (by omega)]
  rw [hdecomp]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun k hk => ?_)
    (Ideal.mul_mem_right G _ (Ideal.pow_mem_pow ps_X_mem_max N))
  obtain ⟨q, hq⟩ := h k (Finset.mem_range.mp hk)
  rw [hq, map_mul, map_pow, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ps_C_three_mem_max N)

lemma ps_dvd_coeff_of_mem_max_pow :
    ∀ {N : ℕ} {F : PowerSeries ℤ_[3]},
      F ∈ IsLocalRing.maximalIdeal (PowerSeries ℤ_[3]) ^ N →
      ∀ {k : ℕ}, k < N → (3 : ℤ_[3]) ^ (N - k) ∣ psCoeff k F
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | N + 1, F, hF, k, hk => by
    rw [pow_succ] at hF
    refine Submodule.mul_induction_on hF (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [psCoeff, PowerSeries.coeff_mul]
      refine Finset.dvd_sum fun p hp => ?_
      have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      rcases eq_or_ne p.2 0 with hp2 | hp2
      · have hp1 : p.1 = k := by omega
        have hb3 : (3 : ℤ_[3]) ∣ psCoeff 0 b := by
          rw [psCoeff, PowerSeries.coeff_zero_eq_constantCoeff]
          exact (ps_mem_maximalIdeal b).mp hb
        rw [hp2, hp1]
        by_cases hkN : k < N
        · have ha3 := ps_dvd_coeff_of_mem_max_pow ha hkN
          rw [show N + 1 - k = (N - k) + 1 by omega, pow_succ]
          exact mul_dvd_mul ha3 hb3
        · have hk_eq : k = N := by omega
          rw [hk_eq, show N + 1 - N = 1 by omega, pow_one]
          exact dvd_mul_of_dvd_right hb3 _
      · have hp1 : p.1 < N := by omega
        have ha3 := ps_dvd_coeff_of_mem_max_pow ha hp1
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (by omega)) ha3) _
    · rw [psCoeff, map_add]; exact dvd_add hx hy

instance isAdicComplete_psZ3 :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℤ_[3])) (PowerSeries ℤ_[3]) where
  prec' f hf := by
    have hsub : ∀ {m n : ℕ}, m ≤ n →
        f m - f n ∈ IsLocalRing.maximalIdeal (PowerSeries ℤ_[3]) ^ m := fun {m n} hmn => by
      have hs := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hs
      exact hs
    have hcoeff_dvd : ∀ k m n : ℕ, m ≤ n →
        (3 : ℤ_[3]) ^ m ∣
          psCoeff k (f (k + m)) - psCoeff k (f (k + n)) := by
      intro k m n hmn
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hd := ps_dvd_coeff_of_mem_max_pow (hsub (show k + m ≤ k + n by omega))
          (k := k) (by omega)
        rwa [Nat.add_sub_cancel_left, psCoeff, map_sub] at hd
    have hcau : ∀ k : ℕ, CauchySeq (fun m : ℕ => psCoeff k (f (k + m))) := fun k => by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 : ℝ)⁻¹ < 1)
      refine ⟨M, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hd : (3 : ℤ_[3]) ^ M ∣
          psCoeff k (f (k + m)) - psCoeff k (f (k + n)) := by
        rcases le_total m n with hle | hle
        · exact dvd_trans (pow_dvd_pow 3 hm) (hcoeff_dvd k m n hle)
        · rw [← dvd_neg, neg_sub]
          exact dvd_trans (pow_dvd_pow 3 hn) (hcoeff_dvd k n m hle)
      refine (padicInt_dvd_three_pow_iff_norm.mp hd).trans_lt ?_
      rwa [← inv_three_pow_eq_zpow]
    choose c hc using fun k => cauchySeq_tendsto_of_complete (hcau k)
    refine ⟨PowerSeries.mk c, fun M => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hsp : f M - PowerSeries.mk c =
        (f M - f (2 * M)) + (f (2 * M) - PowerSeries.mk c) := by ring
    rw [hsp]
    refine Ideal.add_mem _ (hsub (by omega)) (ps_mem_max_pow_of_coeff fun k hk => ?_)
    rw [psCoeff, map_sub, PowerSeries.coeff_mk, padicInt_dvd_three_pow_iff_norm]
    have htend : Filter.Tendsto
        (fun n : ℕ => ‖psCoeff k (f (2 * M)) - psCoeff k (f (k + n))‖)
        Filter.atTop (nhds ‖psCoeff k (f (2 * M)) - c k‖) :=
      (continuous_norm.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp (hc k)
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨2 * M - k, fun n hn => ?_⟩)
    refine padicInt_dvd_three_pow_iff_norm.mp ?_
    have hd := hcoeff_dvd k (2 * M - k) n hn
    rw [show k + (2 * M - k) = 2 * M by omega] at hd
    exact dvd_trans (pow_dvd_pow 3 (by omega)) hd

lemma ringEquiv_isUnit_preimage {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : IsUnit (e x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨⟨e.symm u.1, e.symm (↑u⁻¹ : S),
    by rw [← map_mul, u.mul_inv, map_one],
    by rw [← map_mul, u.inv_mul, map_one]⟩, e.injective ?_⟩
  change e (e.symm u.1) = e x
  rw [e.apply_symm_apply]; exact hu

lemma ringEquiv_isLocalRing {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (e : R ≃+* S) : IsLocalRing R :=
  have _ : Nontrivial R := e.toEquiv.nontrivial
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (e a) with h | h
    · exact Or.inl (ringEquiv_isUnit_preimage e h)
    · refine Or.inr (ringEquiv_isUnit_preimage e ?_)
      rwa [map_sub, map_one]

noncomputable def psCoeffAlg : CoeffAlg 3 (ZMod 3) where
  Carrier := PowerSeries ℤ_[3]
  str := PowerSeries.C.comp (WittVector.equiv 3).toRingHom
  str_isLocal := ⟨fun w hw => by
    rw [RingHom.comp_apply, PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.constantCoeff_C] at hw
    exact ringEquiv_isUnit_preimage (WittVector.equiv 3) hw⟩
  res := (PadicInt.toZMod (p := 3)).comp (PowerSeries.constantCoeff (R := ℤ_[3]))
  res_comp_str := by
    have _ : IsLocalRing (WittVector 3 (ZMod 3)) := ringEquiv_isLocalRing (WittVector.equiv 3)
    exact local_ringHom_zmod3_unique _ _
  ker_res := by
    ext F
    rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ps_mem_maximalIdeal]
    rfl

/-- Mahler binomial coefficients `binomZ3 s k = binom(s, k) ∈ ℤ_[3]` and binomial series
`binomPS s = (1 + X)^s ∈ ℤ_[3]⟦X⟧`. -/
noncomputable def binomQp (s : ℤ_[3]) (k : ℕ) : ℚ_[3] :=
  (∏ i ∈ Finset.range k, ((s : ℚ_[3]) - (i : ℚ_[3]))) / ((Nat.factorial k : ℕ) : ℚ_[3])

lemma binomQp_natCast (m k : ℕ) : binomQp (m : ℤ_[3]) k = (m.choose k : ℚ_[3]) := by
  induction k with
  | zero => simp [binomQp]
  | succ k ih =>
    have hfac : ((Nat.factorial (k + 1) : ℕ) : ℚ_[3]) =
        ((k + 1 : ℕ) : ℚ_[3]) * ((Nat.factorial k : ℕ) : ℚ_[3]) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hk1_ne : ((k + 1 : ℕ) : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : binomQp (m : ℤ_[3]) (k + 1) =
        binomQp (m : ℤ_[3]) k * ((m : ℚ_[3]) - (k : ℚ_[3])) / ((k + 1 : ℕ) : ℚ_[3]) := by
      simp only [binomQp, Finset.prod_range_succ, hfac, PadicInt.coe_natCast]
      field_simp
    rw [hstep, ih]
    rcases le_or_gt k m with hkm | hmk
    · have hid := Nat.choose_succ_right_eq m k
      have hsub : ((m : ℚ_[3]) - (k : ℚ_[3])) = ((m - k : ℕ) : ℚ_[3]) :=
        (Nat.cast_sub hkm).symm
      rw [hsub, ← Nat.cast_mul, ← hid, Nat.cast_mul, mul_div_cancel_right₀ _ hk1_ne]
    · rw [Nat.choose_eq_zero_of_lt hmk, Nat.choose_eq_zero_of_lt (by omega)]
      simp

lemma continuous_binomQp (k : ℕ) : Continuous (fun s : ℤ_[3] => binomQp s k) := by
  unfold binomQp
  refine Continuous.div_const ?_ _
  exact continuous_finsetProd _ fun i _ => continuous_subtype_val.sub continuous_const

lemma tendsto_appr_padicInt (s : ℤ_[3]) :
    Filter.Tendsto (fun n : ℕ => ((PadicInt.appr s n : ℕ) : ℤ_[3])) Filter.atTop (nhds s) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 : ℝ)⁻¹ < 1)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hd : (3 : ℤ_[3]) ^ n ∣ s - (PadicInt.appr s n : ℤ_[3]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec n s)
  refine (padicInt_dvd_three_pow_iff_norm.mp (dvd_trans (pow_dvd_pow 3 hn) hd)).trans_lt ?_
  rwa [← inv_three_pow_eq_zpow]

lemma norm_binomQp_le_one (s : ℤ_[3]) (k : ℕ) : ‖binomQp s k‖ ≤ 1 := by
  have ht := (continuous_norm.comp (continuous_binomQp k)).continuousAt.tendsto.comp
    (tendsto_appr_padicInt s)
  refine le_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
  change ‖binomQp (PadicInt.appr s n : ℤ_[3]) k‖ ≤ 1
  rw [binomQp_natCast]
  exact PadicInt.norm_le_one ((PadicInt.appr s n).choose k : ℤ_[3])

noncomputable def binomZ3 (s : ℤ_[3]) (k : ℕ) : ℤ_[3] :=
  ⟨binomQp s k, norm_binomQp_le_one s k⟩

lemma continuous_binomZ3 (k : ℕ) : Continuous (fun s : ℤ_[3] => binomZ3 s k) :=
  (continuous_binomQp k).subtype_mk _

lemma binomZ3_natCast (m k : ℕ) : binomZ3 (m : ℤ_[3]) k = (m.choose k : ℤ_[3]) :=
  Subtype.ext (binomQp_natCast m k)

lemma binomZ3_zero_right (s : ℤ_[3]) : binomZ3 s 0 = 1 :=
  Subtype.ext (by simp [binomZ3, binomQp])

lemma binomZ3_zero_left (k : ℕ) : binomZ3 0 k = if k = 0 then 1 else 0 := by
  have h := binomZ3_natCast 0 k
  rw [Nat.cast_zero] at h
  rw [h]
  cases k <;> simp

lemma binomZ3_vandermonde (s t : ℤ_[3]) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k, binomZ3 s p.1 * binomZ3 t p.2 = binomZ3 (s + t) k := by
  have hnat : ∀ m n : ℕ,
      ∑ p ∈ Finset.antidiagonal k, binomZ3 (m : ℤ_[3]) p.1 * binomZ3 (n : ℤ_[3]) p.2 =
        binomZ3 ((m : ℤ_[3]) + (n : ℤ_[3])) k := fun m n => by
    have hsum : ∑ p ∈ Finset.antidiagonal k,
        binomZ3 (m : ℤ_[3]) p.1 * binomZ3 (n : ℤ_[3]) p.2 =
        ((∑ p ∈ Finset.antidiagonal k, m.choose p.1 * n.choose p.2 : ℕ) : ℤ_[3]) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun p _ => by
        rw [binomZ3_natCast, binomZ3_natCast, Nat.cast_mul]
    rw [hsum, ← Nat.add_choose_eq, ← binomZ3_natCast, Nat.cast_add]
  let diffFn : ℤ_[3] → ℤ_[3] → ℤ_[3] := fun u v =>
    (∑ p ∈ Finset.antidiagonal k, binomZ3 u p.1 * binomZ3 v p.2) - binomZ3 (u + v) k
  have hfix_m : ∀ m : ℕ, diffFn (m : ℤ_[3]) t = 0 := fun m => by
    have hc : Continuous (fun v : ℤ_[3] => ‖diffFn (m : ℤ_[3]) v‖) :=
      continuous_norm.comp ((continuous_finsetSum _ fun p _ =>
        continuous_const.mul (continuous_binomZ3 p.2)).sub
        ((continuous_binomZ3 k).comp (continuous_const.add continuous_id)))
    refine norm_le_zero_iff.mp (le_of_tendsto
      (hc.continuousAt.tendsto.comp (tendsto_appr_padicInt t))
      (Filter.Eventually.of_forall fun n => ?_))
    change ‖diffFn (m : ℤ_[3]) ((PadicInt.appr t n : ℕ) : ℤ_[3])‖ ≤ 0
    simp only [diffFn, hnat, sub_self, norm_zero, le_rfl]
  have hc2 : Continuous (fun u : ℤ_[3] => ‖diffFn u t‖) :=
    continuous_norm.comp ((continuous_finsetSum _ fun p _ =>
      (continuous_binomZ3 p.1).mul continuous_const).sub
      ((continuous_binomZ3 k).comp (continuous_id.add continuous_const)))
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto
    (hc2.continuousAt.tendsto.comp (tendsto_appr_padicInt s))
    (Filter.Eventually.of_forall fun m => ?_)))
  change ‖diffFn ((PadicInt.appr s m : ℕ) : ℤ_[3]) t‖ ≤ 0
  rw [hfix_m, norm_zero]

noncomputable def binomPS (s : ℤ_[3]) : PowerSeries ℤ_[3] :=
  PowerSeries.mk (binomZ3 s)

lemma binomPS_zero : binomPS 0 = 1 := by
  ext k
  rw [binomPS, PowerSeries.coeff_mk, binomZ3_zero_left, PowerSeries.coeff_one]

lemma binomPS_add (s t : ℤ_[3]) : binomPS (s + t) = binomPS s * binomPS t := by
  ext k
  simp only [binomPS, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  exact (binomZ3_vandermonde s t k).symm

noncomputable def binomPSUnit (s : ℤ_[3]) : (PowerSeries ℤ_[3])ˣ where
  val := binomPS s
  inv := binomPS (-s)
  val_inv := by rw [← binomPS_add, add_neg_cancel, binomPS_zero]
  inv_val := by rw [← binomPS_add, neg_add_cancel, binomPS_zero]

lemma padicInt_dvd_of_toZModPow_eq {r : ℕ} {a b : ℤ_[3]}
    (h : PadicInt.toZModPow r a = PadicInt.toZModPow r b) :
    (3 : ℤ_[3]) ^ r ∣ a - b := by
  have hmem : a - b ∈ RingHom.ker (PadicInt.toZModPow r) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
  exact hmem

lemma psCoeff_binomPS (s : ℤ_[3]) (k : ℕ) : psCoeff k (binomPS s) = binomZ3 s k :=
  PowerSeries.coeff_mk k (binomZ3 s)

lemma binomPS_cont (s₀ : ℤ_[3]) (N : ℕ) :
    ∃ r : ℕ, ∀ s : ℤ_[3],
      PadicInt.toZModPow r s = PadicInt.toZModPow r s₀ →
        binomPS s - binomPS s₀ ∈ IsLocalRing.maximalIdeal (PowerSeries ℤ_[3]) ^ N := by
  have hper_k : ∀ k : ℕ, ∃ r : ℕ, ∀ s : ℤ_[3],
      PadicInt.toZModPow r s = PadicInt.toZModPow r s₀ →
        (3 : ℤ_[3]) ^ N ∣ binomZ3 s k - binomZ3 s₀ k := fun k => by
    have hc : ContinuousAt (fun s : ℤ_[3] => binomZ3 s k) s₀ :=
      (continuous_binomZ3 k).continuousAt
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hball⟩ := hc ((3 : ℝ) ^ (-(N : ℤ))) (by positivity)
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (3 : ℝ)⁻¹ < 1)
    refine ⟨r, fun s hs => ?_⟩
    have hdvd : (3 : ℤ_[3]) ^ r ∣ s - s₀ := padicInt_dvd_of_toZModPow_eq hs
    have hdist : dist s s₀ < δ := by
      rw [dist_eq_norm]
      exact (padicInt_dvd_three_pow_iff_norm.mp hdvd).trans_lt
        (by rwa [← inv_three_pow_eq_zpow])
    exact padicInt_dvd_three_pow_iff_norm.mpr (by
      simpa only [dist_eq_norm] using (hball hdist).le)
  choose rf hrf using hper_k
  let R : ℕ := (Finset.range N).sup rf
  refine ⟨R, fun s hs => ps_mem_max_pow_of_coeff fun k hk => ?_⟩
  have hsub : psCoeff k (binomPS s - binomPS s₀) = binomZ3 s k - binomZ3 s₀ k := by
    change (PowerSeries.coeff (R := ℤ_[3]) k) (binomPS s - binomPS s₀) = _
    rw [map_sub]; exact congr_arg₂ (· - ·) (psCoeff_binomPS s k) (psCoeff_binomPS s₀ k)
  rw [hsub]
  refine hrf k s ?_
  have hle : rf k ≤ R := Finset.le_sup (Finset.mem_range.mpr hk)
  rw [← padic_cast_toZModPow hle s, ← padic_cast_toZModPow hle s₀, hs]

noncomputable def rhoT : G3 →* Matrix.GeneralLinearGroup (Fin 2) psCoeffAlg.Carrier where
  toFun g := diagGL (binomPSUnit (ell3Val g))
  map_one' := by
    change diagGLHom (binomPSUnit (ell3Val 1)) = 1
    have h1 : binomPSUnit (ell3Val 1) = 1 := Units.ext (by rw [ell3Val_one]; exact binomPS_zero)
    rw [h1, map_one]
  map_mul' g₁ g₂ := by
    change diagGLHom (binomPSUnit (ell3Val (g₁ * g₂))) =
      diagGLHom (binomPSUnit (ell3Val g₁)) * diagGLHom (binomPSUnit (ell3Val g₂))
    rw [← map_mul]
    congr 1
    exact Units.ext (by rw [ell3Val_mul]; exact binomPS_add _ _)

lemma isFramedLift_rhoT :
    IsFramedLift 3 (⊥ : IntermediateField ℚ_[3] AlgCl3) (ZMod 3) 1 psCoeffAlg rhoT := by
  refine ⟨fun i j g₀ N => ?_, fun g i j => ?_⟩
  · obtain ⟨r, hr⟩ := binomPS_cont (ell3Val g₀) N
    obtain ⟨U, hU, hmod⟩ := ell3_open_mod g₀ r
    refine ⟨U, hU, fun g hg => ?_⟩
    change (Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ_[3])) i j -
        (Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ_[3])) i j ∈ _
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = 0
      · subst h0; exact hr (ell3Val g) (hmod g hg)
      · have h1 : (rhoT g).1 i i = 1 := by simp [rhoT, diagGL, h0]
        have h2 : (rhoT g₀).1 i i = 1 := by simp [rhoT, diagGL, h0]
        change (rhoT g).1 i i - (rhoT g₀).1 i i ∈ _
        rw [h1, h2, sub_self]; exact Submodule.zero_mem _
    · have h1 : (rhoT g).1 i j = 0 := by simp [rhoT, diagGL, hij]
      have h2 : (rhoT g₀).1 i j = 0 := by simp [rhoT, diagGL, hij]
      change (rhoT g).1 i j - (rhoT g₀).1 i j ∈ _
      rw [h1, h2, sub_self]; exact Submodule.zero_mem _
  · by_cases hij : i = j
    · subst hij
      by_cases h0 : i = 0
      · subst h0
        change PadicInt.toZMod (binomZ3 (ell3Val g) 0) = 1
        rw [binomZ3_zero_right, map_one]
      · have h1 : (rhoT g).1 i i = 1 := by simp [rhoT, diagGL, h0]
        rw [h1, map_one]; exact (Matrix.one_apply_eq i).symm
    · have h1 : (rhoT g).1 i j = 0 := by simp [rhoT, diagGL, hij]
      have h2 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j = 0 := Matrix.one_apply_ne hij
      rw [h1, map_zero]; exact h2.symm

/-- Convergent evaluation `evalPS E t : ℤ_3⟦X⟧ →+* E` for `t ∈ E` with `‖t‖ < 1`. -/
lemma evalPS_term_norm_le {E : IntermediateField ℚ_[3] AlgCl3} {t : E}
    (F : PowerSeries ℤ_[3]) (k : ℕ) :
    ‖algebraMap ℚ_[3] E (psCoeff k F : ℚ_[3]) * t ^ k‖ ≤ ‖(t : AlgCl3)‖ ^ k := by
  change ‖algebraMap ℚ_[3] AlgCl3 (psCoeff k F : ℚ_[3]) * (t : AlgCl3) ^ k‖ ≤ _
  rw [norm_mul, norm_algMap_eq, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

lemma evalPS_summable (E : IntermediateField ℚ_[3] AlgCl3) [FiniteDimensional ℚ_[3] E]
    (t : E) (ht : ‖(t : AlgCl3)‖ < 1) (F : PowerSeries ℤ_[3]) :
    Summable (fun k : ℕ => algebraMap ℚ_[3] E (psCoeff k F : ℚ_[3]) * t ^ k) := by
  have _ : CompleteSpace E := FiniteDimensional.complete ℚ_[3] E
  have _ : IsUltrametricDist E := ⟨fun x y z => by
    change ‖(x : AlgCl3) - (z : AlgCl3)‖ ≤
      max ‖(x : AlgCl3) - (y : AlgCl3)‖ ‖(y : AlgCl3) - (z : AlgCl3)‖
    simpa only [sub_add_sub_cancel] using
      (PadicAlgCl.isNonarchimedean 3) ((x : AlgCl3) - (y : AlgCl3)) ((y : AlgCl3) - (z : AlgCl3))⟩
  refine ultrametric_summable_of_tendsto_zero (Metric.tendsto_atTop.mpr fun ε hε => ?_)
  rcases eq_or_lt_of_le (norm_nonneg (t : AlgCl3)) with ht0 | htpos
  · refine ⟨1, fun k hk => ?_⟩
    rw [dist_zero_right]
    refine (evalPS_term_norm_le F k).trans_lt ?_
    rw [← ht0, zero_pow (by omega)]; exact hε
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε ht
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_zero_right]
    exact (evalPS_term_norm_le F k).trans_lt
      ((pow_le_pow_of_le_one htpos.le ht.le hk).trans_lt hN)

lemma ultrametric_norm_tsum_le {E : IntermediateField ℚ_[3] AlgCl3} {f : ℕ → E}
    (hf : Summable f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k : ℕ, ‖f k‖ ≤ B) :
    ‖∑' k : ℕ, f k‖ ≤ B := by
  have hpart : ∀ M : ℕ, ‖∑ k ∈ Finset.range M, f k‖ ≤ B := fun M => by
    induction M with
    | zero => simpa using hB0
    | succ M ih =>
      rw [Finset.sum_range_succ]
      exact (ultrametric_alg _ _).trans (max_le ih (hB M))
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hf.hasSum.tendsto_sum_nat)
    (Filter.Eventually.of_forall hpart)

noncomputable def evalPS (E : IntermediateField ℚ_[3] AlgCl3) [FiniteDimensional ℚ_[3] E]
    (t : E) (ht : ‖(t : AlgCl3)‖ < 1) : PowerSeries ℤ_[3] →+* E where
  toFun F := ∑' k : ℕ, algebraMap ℚ_[3] E (psCoeff k F : ℚ_[3]) * t ^ k
  map_zero' := by simp [psCoeff]
  map_one' := by
    rw [tsum_eq_single 0]
    · simp [psCoeff]
    · intro k hk; simp [psCoeff, PowerSeries.coeff_one, hk]
  map_add' F G := by
    have hadd : ∀ k : ℕ,
        algebraMap ℚ_[3] E (psCoeff k (F + G) : ℚ_[3]) * t ^ k =
          algebraMap ℚ_[3] E (psCoeff k F : ℚ_[3]) * t ^ k +
            algebraMap ℚ_[3] E (psCoeff k G : ℚ_[3]) * t ^ k := fun k => by
      rw [psCoeff, map_add, PadicInt.coe_add, map_add, add_mul]
    simp_rw [hadd]
    exact (evalPS_summable E t ht F).tsum_add (evalPS_summable E t ht G)
  map_mul' F G := by
    let a : ℕ → E := fun k => algebraMap ℚ_[3] E (psCoeff k F : ℚ_[3]) * t ^ k
    let b : ℕ → E := fun k => algebraMap ℚ_[3] E (psCoeff k G : ℚ_[3]) * t ^ k
    let c : ℕ → E := fun k => algebraMap ℚ_[3] E (psCoeff k (F * G) : ℚ_[3]) * t ^ k
    have ha := (evalPS_summable E t ht F).hasSum.tendsto_sum_nat
    have hb := (evalPS_summable E t ht G).hasSum.tendsto_sum_nat
    have hc := (evalPS_summable E t ht (F * G)).hasSum.tendsto_sum_nat
    have hdiff : Filter.Tendsto
        (fun M : ℕ => (∑ i ∈ Finset.range M, a i) * (∑ j ∈ Finset.range M, b j) -
          ∑ k ∈ Finset.range M, c k) Filter.atTop (nhds 0) := by
      have hnorm_le : ∀ M : ℕ,
          ‖(∑ i ∈ Finset.range M, a i) * (∑ j ∈ Finset.range M, b j) -
            ∑ k ∈ Finset.range M, c k‖ ≤ ‖(t : AlgCl3)‖ ^ M := fun M => by
        let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M
        let S₀ : Finset (ℕ × ℕ) := (Finset.range M).biUnion Finset.antidiagonal
        have hS₀ : S₀ ⊆ S := fun p hp => by
          obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
          rw [Finset.mem_range] at hk
          have := Finset.mem_antidiagonal.mp hpk
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩
        have hprod : (∑ i ∈ Finset.range M, a i) * (∑ j ∈ Finset.range M, b j) =
            ∑ p ∈ S, a p.1 * b p.2 := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hc_eq : ∑ k ∈ Finset.range M, c k = ∑ p ∈ S₀, a p.1 * b p.2 := by
          rw [Finset.sum_biUnion fun k₁ _ k₂ _ hne =>
            Finset.disjoint_left.mpr fun p h1 h2 =>
              hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcm : (psCoeff k (F * G) : ℚ_[3]) =
              ∑ p ∈ Finset.antidiagonal k, (psCoeff p.1 F : ℚ_[3]) * (psCoeff p.2 G : ℚ_[3]) := by
            rw [psCoeff, PowerSeries.coeff_mul, PadicInt.coe_sum]
            exact Finset.sum_congr rfl fun p _ => PadicInt.coe_mul _ _
          simp only [c, a, b, hcm, map_sum, map_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
        have hrem : (∑ i ∈ Finset.range M, a i) * (∑ j ∈ Finset.range M, b j) -
            ∑ k ∈ Finset.range M, c k = ∑ p ∈ S \ S₀, a p.1 * b p.2 := by
          rw [hprod, hc_eq, ← Finset.sum_sdiff hS₀, add_sub_cancel_right]
        rw [hrem]
        have hbd : ∀ p ∈ S \ S₀, ‖a p.1 * b p.2‖ ≤ ‖(t : AlgCl3)‖ ^ M := fun p hp => by
          have hnot : ¬ p.1 + p.2 < M := fun hlt =>
            (Finset.mem_sdiff.mp hp).2
              (Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr hlt,
                Finset.mem_antidiagonal.mpr rfl⟩)
          have hge : M ≤ p.1 + p.2 := by omega
          change ‖(a p.1 : AlgCl3) * (b p.2 : AlgCl3)‖ ≤ _
          rw [norm_mul]
          calc ‖(a p.1 : AlgCl3)‖ * ‖(b p.2 : AlgCl3)‖
              ≤ ‖(t : AlgCl3)‖ ^ p.1 * ‖(t : AlgCl3)‖ ^ p.2 :=
                mul_le_mul (evalPS_term_norm_le F p.1) (evalPS_term_norm_le G p.2)
                  (norm_nonneg _) (by positivity)
            _ = ‖(t : AlgCl3)‖ ^ (p.1 + p.2) := (pow_add _ _ _).symm
            _ ≤ ‖(t : AlgCl3)‖ ^ M := pow_le_pow_of_le_one (norm_nonneg _) ht.le hge
        have hfin : ∀ T : Finset (ℕ × ℕ),
            (∀ p ∈ T, ‖a p.1 * b p.2‖ ≤ ‖(t : AlgCl3)‖ ^ M) →
            ‖∑ p ∈ T, a p.1 * b p.2‖ ≤ ‖(t : AlgCl3)‖ ^ M := by
          intro T
          refine Finset.induction_on T (fun _ => by simp)
            fun p T hpT ih hT => ?_
          rw [Finset.sum_insert hpT]
          exact (ultrametric_alg _ _).trans (max_le (hT p (Finset.mem_insert_self p T))
            (ih fun q hq => hT q (Finset.mem_insert_of_mem hq)))
        exact hfin (S \ S₀) hbd
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (t : AlgCl3)) ht
      rw [Metric.tendsto_atTop] at hpow
      obtain ⟨N, hN⟩ := hpow ε hε
      refine ⟨N, fun M hM => ?_⟩
      rw [dist_zero_right]
      exact (hnorm_le M).trans_lt (by
        simpa [dist_zero_right, abs_of_nonneg (pow_nonneg (norm_nonneg (t : AlgCl3)) M)] using
          hN M hM)
    have hmul_tend : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, c k) Filter.atTop
        (nhds ((∑' i, a i) * (∑' j, b j))) := by
      have hs := (ha.mul hb).sub hdiff
      rw [sub_zero] at hs
      exact hs.congr fun M => sub_sub_cancel _ _
    exact tendsto_nhds_unique hc hmul_tend

lemma isIntegralLocalPoint_evalPS (E : IntermediateField ℚ_[3] AlgCl3)
    [FiniteDimensional ℚ_[3] E] (t : E) (ht : ‖(t : AlgCl3)‖ < 1) :
    IsIntegralLocalPoint 3 E (evalPS E t ht) := by
  refine ⟨fun F => ?_, fun F hF => ?_⟩
  · exact ultrametric_norm_tsum_le (evalPS_summable E t ht F) zero_le_one fun k =>
      (evalPS_term_norm_le F k).trans (pow_le_one₀ (norm_nonneg _) ht.le)
  · set B : ℝ := max (3 : ℝ)⁻¹ ‖(t : AlgCl3)‖
    have hB_lt : B < 1 := max_lt (by norm_num) ht
    have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
    refine (ultrametric_norm_tsum_le (evalPS_summable E t ht F) hB0 fun k => ?_).trans_lt hB_lt
    cases k with
    | zero =>
      have hn : ‖psCoeff 0 F‖ ≤ (3 : ℝ)⁻¹ := by
        obtain ⟨q, hq⟩ := (ps_mem_maximalIdeal F).mp hF
        have hq' : psCoeff 0 F = 3 * q := by
          rw [psCoeff, PowerSeries.coeff_zero_eq_constantCoeff, hq]
        have h3z : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := PadicInt.norm_p (p := 3)
        rw [hq', norm_mul, h3z]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)
      rw [pow_zero, mul_one]
      have heq0 : ‖algebraMap ℚ_[3] E (psCoeff 0 F : ℚ_[3])‖ = ‖psCoeff 0 F‖ := by
        have h1 : ‖algebraMap ℚ_[3] E (psCoeff 0 F : ℚ_[3])‖ =
            ‖algebraMap ℚ_[3] AlgCl3 (psCoeff 0 F : ℚ_[3])‖ := rfl
        rw [h1, norm_algMap_eq]; rfl
      rw [heq0]
      exact hn.trans (le_max_left _ _)
    | succ k =>
      refine (evalPS_term_norm_le F (k + 1)).trans ?_
      rw [pow_succ']
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht.le)).trans
        (le_max_right _ _)

lemma evalPS_binomPS_nat (E : IntermediateField ℚ_[3] AlgCl3) [FiniteDimensional ℚ_[3] E]
    (t : E) (ht : ‖(t : AlgCl3)‖ < 1) (m : ℕ) :
    evalPS E t ht (binomPS (m : ℤ_[3])) = (1 + t) ^ m := by
  change ∑' k : ℕ, algebraMap ℚ_[3] E (psCoeff k (binomPS (m : ℤ_[3])) : ℚ_[3]) *
    t ^ k = (1 + t) ^ m
  rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    have h0 : psCoeff k (binomPS (m : ℤ_[3])) = 0 := by
      rw [psCoeff, binomPS, PowerSeries.coeff_mk, binomZ3_natCast,
        Nat.choose_eq_zero_of_lt hk, Nat.cast_zero]
    rw [h0, PadicInt.coe_zero, map_zero, zero_mul]]
  rw [add_comm (1 : E) t, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (psCoeff k (binomPS (m : ℤ_[3])) : ℚ_[3]) = (m.choose k : ℚ_[3]) := by
    rw [psCoeff, binomPS, PowerSeries.coeff_mk, binomZ3_natCast, PadicInt.coe_natCast]
  rw [hc, map_natCast, one_pow, mul_one, mul_comm]

lemma continuous_algMap_Qp (E : IntermediateField ℚ_[3] AlgCl3) :
    Continuous (algebraMap ℚ_[3] E) :=
  Metric.continuous_iff.mpr fun q ε hε =>
    ⟨ε, hε, fun {q'} hq' => by
      have heq : dist (algebraMap ℚ_[3] E q') (algebraMap ℚ_[3] E q) = dist q' q := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact norm_algMap_eq (q' - q)
      rwa [heq]⟩

lemma continuous_evalPS_binomPS (E : IntermediateField ℚ_[3] AlgCl3)
    [FiniteDimensional ℚ_[3] E] (t : E) (ht : ‖(t : AlgCl3)‖ < 1) :
    Continuous (fun s : ℤ_[3] => evalPS E t ht (binomPS s)) := by
  have _ : CompleteSpace E := FiniteDimensional.complete ℚ_[3] E
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (t : AlgCl3)) ht
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨K, hK⟩ := hpow (ε / 2) (by linarith)
  have hK_lt : ‖(t : AlgCl3)‖ ^ K < ε / 2 := by
    simpa [dist_zero_right, abs_of_nonneg (pow_nonneg (norm_nonneg (t : AlgCl3)) K)] using
      hK K le_rfl
  let head : ℤ_[3] → E := fun s =>
    ∑ k ∈ Finset.range K, algebraMap ℚ_[3] E (binomZ3 s k : ℚ_[3]) * t ^ k
  have hhead_cont : Continuous head := continuous_finsetSum _ fun k _ =>
    (((continuous_algMap_Qp E).comp
      (continuous_subtype_val.comp (continuous_binomZ3 k))).mul continuous_const)
  have htail : ∀ s : ℤ_[3], ‖evalPS E t ht (binomPS s) - head s‖ ≤ ‖(t : AlgCl3)‖ ^ K := fun s => by
    let f : ℕ → E := fun k => algebraMap ℚ_[3] E (psCoeff k (binomPS s) : ℚ_[3]) * t ^ k
    have hsf : Summable f := evalPS_summable E t ht (binomPS s)
    have hhead_eq : head s = ∑ k ∈ Finset.range K, f k :=
      Finset.sum_congr rfl fun k _ => by simp only [f, psCoeff_binomPS]
    have hsum_split : (∑ k ∈ Finset.range K, f k) + (∑' j : ℕ, f (j + K)) = ∑' k : ℕ, f k :=
      hsf.sum_add_tsum_nat_add K
    have hsh : evalPS E t ht (binomPS s) - head s = ∑' j : ℕ, f (j + K) := by
      change (∑' k : ℕ, f k) - head s = _
      rw [hhead_eq, ← hsum_split, add_sub_cancel_left]
    rw [hsh]
    exact ultrametric_norm_tsum_le (hsf.comp_injective (add_left_injective K))
      (pow_nonneg (norm_nonneg _) K) fun j =>
        (evalPS_term_norm_le (binomPS s) (j + K)).trans
          (pow_le_pow_of_le_one (norm_nonneg _) ht.le (by omega))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hhead_cont.continuousAt (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun {s} hs => ?_⟩
  rw [dist_eq_norm]
  have hsp : evalPS E t ht (binomPS s) - evalPS E t ht (binomPS s₀) =
      (evalPS E t ht (binomPS s) - head s) +
        ((head s - head s₀) + (head s₀ - evalPS E t ht (binomPS s₀))) := by ring
  rw [hsp]
  refine (ultrametric_alg _ _).trans_lt (max_lt ((htail s).trans_lt (by linarith)) ?_)
  refine (ultrametric_alg _ _).trans_lt (max_lt ?_ ?_)
  · have hb : ‖head s - head s₀‖ < ε / 2 := by simpa [dist_eq_norm] using hball hs
    change ‖head s - head s₀‖ < ε; linarith
  · change ‖head s₀ - evalPS E t ht (binomPS s₀)‖ < ε
    rw [norm_sub_rev]; exact (htail s₀).trans_lt (by linarith)

lemma pi3_mem_Kcyc_succ (n : ℕ) : pi3 n ∈ Kcyc (n + 1) :=
  sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (one_mem _)

lemma norm_pi3_elem_lt_one (n : ℕ) :
    ‖((⟨pi3 n, pi3_mem_Kcyc_succ n⟩ : Kcyc (n + 1)) : AlgCl3)‖ < 1 :=
  norm_pi3_lt_one n

lemma evalPS_pi3_rhoT (n : ℕ) (g : G3) (i j : Fin 2) :
    evalPS (Kcyc (n + 1)) ⟨pi3 n, pi3_mem_Kcyc_succ n⟩ (norm_pi3_elem_lt_one n) ((rhoT g).1 i j) =
      (rhoFin n g).1 i j := by
  let ev := evalPS (Kcyc (n + 1)) ⟨pi3 n, pi3_mem_Kcyc_succ n⟩ (norm_pi3_elem_lt_one n)
  have hval : ev (binomPS (ell3Val g)) = (rhoFinUnit n g : Kcyc (n + 1)) := by
    let seq : ℕ → ℤ_[3] := fun k => (PadicInt.appr (ell3Val g) (n + 1 + k) : ℤ_[3])
    have hseq : Filter.Tendsto seq Filter.atTop (nhds (ell3Val g)) :=
      (tendsto_appr_padicInt (ell3Val g)).comp
        (Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ n + 1 + k by omega) Filter.tendsto_id)
    have htend := (continuous_evalPS_binomPS (Kcyc (n + 1)) ⟨pi3 n, pi3_mem_Kcyc_succ n⟩
      (norm_pi3_elem_lt_one n)).continuousAt.tendsto.comp hseq
    have hconst : ∀ k : ℕ, ev (binomPS (seq k)) = (rhoFinUnit n g : Kcyc (n + 1)) := fun k => by
      rw [evalPS_binomPS_nat]
      ext
      change (1 + pi3 n) ^ PadicInt.appr (ell3Val g) (n + 1 + k) =
        zeta3 (n + 1) ^ PadicInt.appr (ell3Val g) (n + 1)
      have h1p : 1 + pi3 n = zeta3 (n + 1) := by simp [pi3]
      rw [h1p, zeta3_pow_eq_iff, appr_cast_zmodPow]
      have hc := padic_cast_toZModPow (show n + 1 ≤ n + 1 + k by omega) (ell3Val g)
      rw [← appr_cast_zmodPow, map_natCast] at hc
      exact hc
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun k => (hconst k).symm)
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i = 0
    · subst h0; exact hval
    · have h1 : (rhoT g).1 i i = 1 := by simp [rhoT, diagGL, h0]
      have h2 : (rhoFin n g).1 i i = 1 := by simp [rhoFin, diagGLHom, diagGL, h0]
      rw [h1, h2]; exact map_one ev
  · have h1 : (rhoT g).1 i j = 0 := by simp [rhoT, diagGL, hij]
    have h2 : (rhoFin n g).1 i j = 0 := by simp [rhoFin, diagGLHom, diagGL, hij]
    rw [h1, h2]; exact map_zero ev

noncomputable abbrev threeBot : (⊥ : IntermediateField ℚ_[3] AlgCl3) :=
  algebraMap ℚ_[3] (⊥ : IntermediateField ℚ_[3] AlgCl3) 3

lemma norm_three_bot_lt_one : ‖(threeBot : AlgCl3)‖ < 1 := by
  change ‖algebraMap ℚ_[3] AlgCl3 3‖ < 1
  rw [norm_algMap_eq, show ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ from Padic.norm_p (p := 3)]; norm_num

lemma evalPS_three_rhoT (g : G3) (i j : Fin 2) :
    evalPS (⊥ : IntermediateField ℚ_[3] AlgCl3) threeBot norm_three_bot_lt_one
      ((rhoT g).1 i j) = (rho3 g).1 i j := by
  let ev := evalPS (⊥ : IntermediateField ℚ_[3] AlgCl3) threeBot norm_three_bot_lt_one
  have hval : ev (binomPS (ell3Val g)) = (rho3Unit g : (⊥ : IntermediateField ℚ_[3] AlgCl3)) := by
    have htend := (continuous_evalPS_binomPS (⊥ : IntermediateField ℚ_[3] AlgCl3)
      threeBot norm_three_bot_lt_one).continuousAt.tendsto.comp
      (tendsto_appr_padicInt (ell3Val g))
    have hlim : Filter.Tendsto
        (fun k : ℕ => ev (binomPS ((PadicInt.appr (ell3Val g) k : ℕ) : ℤ_[3])))
        Filter.atTop (nhds (rho3Unit g : (⊥ : IntermediateField ℚ_[3] AlgCl3))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 : ℝ)⁻¹ < 1)
      refine ⟨K, fun k hk => ?_⟩
      change ‖ev (binomPS ((PadicInt.appr (ell3Val g) k : ℕ) : ℤ_[3])) -
        (rho3Unit g : (⊥ : IntermediateField ℚ_[3] AlgCl3))‖ < ε
      rw [evalPS_binomPS_nat]
      set m := PadicInt.appr (ell3Val g) k
      have h13 : ((1 : (⊥ : IntermediateField ℚ_[3] AlgCl3)) + threeBot) ^ m =
          algebraMap ℚ_[3] (⊥ : IntermediateField ℚ_[3] AlgCl3)
            (((4 : ℤ_[3]) ^ m : ℤ_[3]) : ℚ_[3]) := by
        rw [threeBot, ← map_one (algebraMap ℚ_[3] (⊥ : IntermediateField ℚ_[3] AlgCl3)),
          ← map_add, ← map_pow]
        have h4 : (1 : ℚ_[3]) + 3 = ((4 : ℤ_[3]) : ℚ_[3]) := by
          change (1 : ℚ_[3]) + 3 = 4; norm_num
        rw [h4, PadicInt.coe_pow]
      rw [h13]
      have hrho : (rho3Unit g : (⊥ : IntermediateField ℚ_[3] AlgCl3)) =
          algebraMap ℚ_[3] (⊥ : IntermediateField ℚ_[3] AlgCl3) ((chi1 g : ℤ_[3]) : ℚ_[3]) := rfl
      rw [hrho, ← map_sub, ← PadicInt.coe_sub]
      change ‖algebraMap ℚ_[3] AlgCl3 ((((4 : ℤ_[3]) ^ m - (chi1 g : ℤ_[3]) : ℤ_[3]) : ℚ_[3]))‖ < ε
      rw [norm_algMap_eq]
      have hdvd : (3 : ℤ_[3]) ^ (k + 1) ∣ (4 : ℤ_[3]) ^ m - (chi1 g : ℤ_[3]) :=
        padicInt_dvd_of_toZModPow_eq (by
          rw [map_pow, map_ofNat]; exact four_pow_appr_ell3 g k)
      have hn := padicInt_dvd_three_pow_iff_norm.mp
        (dvd_trans (pow_dvd_pow 3 (show K ≤ k + 1 by omega)) hdvd)
      exact hn.trans_lt (by rwa [← inv_three_pow_eq_zpow])
    exact tendsto_nhds_unique htend hlim
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i = 0
    · subst h0; exact hval
    · have h1 : (rhoT g).1 i i = 1 := by simp [rhoT, diagGL, h0]
      have h2 : (rho3 g).1 i i = 1 := by simp [rho3, diagGLHom, diagGL, h0]
      rw [h1, h2]; exact map_one ev
  · have h1 : (rhoT g).1 i j = 0 := by simp [rhoT, diagGL, hij]
    have h2 : (rho3 g).1 i j = 0 := by simp [rho3, diagGLHom, diagGL, hij]
    rw [h1, h2]; exact map_zero ev

lemma powerSeries_eq_zero_of_eval_pi3_zero_mod3 {F : PowerSeries ℤ_[3]}
    (hmod : ∃ k : ℕ, ¬ (3 : ℤ_[3]) ∣ psCoeff k F)
    (hev : ∀ n : ℕ, evalPS (Kcyc (n + 1)) ⟨pi3 n, pi3_mem_Kcyc_succ n⟩
      (norm_pi3_elem_lt_one n) F = 0) : False := by
  classical
  set w := Nat.find hmod
  have hw_nd : ¬ (3 : ℤ_[3]) ∣ psCoeff w F := Nat.find_spec hmod
  have hw_lt : ∀ k < w, (3 : ℤ_[3]) ∣ psCoeff k F :=
    fun k hk => not_not.mp (Nat.find_min hmod hk)
  set n : ℕ := w
  have hw_lt_deg : w < 2 * 3 ^ n := by
    have hlt : w < 3 ^ n := Nat.lt_pow_self (by norm_num : 1 < 3)
    omega
  have _ : CompleteSpace (Kcyc (n + 1)) := FiniteDimensional.complete ℚ_[3] (Kcyc (n + 1))
  set t : Kcyc (n + 1) := ⟨pi3 n, pi3_mem_Kcyc_succ n⟩
  have htn : ‖(t : AlgCl3)‖ = (3 : ℝ) ^ (-(1 : ℝ) / (2 * (3 : ℝ) ^ n)) := by
    simpa only [neg_div] using norm_pi3 n
  let f : ℕ → Kcyc (n + 1) := fun k =>
    algebraMap ℚ_[3] (Kcyc (n + 1)) (psCoeff k F : ℚ_[3]) * t ^ k
  have hsf : Summable f := evalPS_summable (Kcyc (n + 1)) t (norm_pi3_elem_lt_one n) F
  have hsplit : evalPS (Kcyc (n + 1)) t (norm_pi3_elem_lt_one n) F =
      f w + ((∑ k ∈ Finset.range w, f k) + ∑' j : ℕ, f (j + (w + 1))) := by
    have h1 := (hsf.sum_add_tsum_nat_add (w + 1)).symm
    change ∑' k, f k = _
    rw [h1, Finset.sum_range_succ]; ring
  have hcw_norm : ‖psCoeff w F‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => hw_nd ?_)
    have hmem : psCoeff w F ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
      rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  have hfw : ‖f w‖ = ‖(t : AlgCl3)‖ ^ w := by
    change ‖algebraMap ℚ_[3] AlgCl3 (psCoeff w F : ℚ_[3]) * (t : AlgCl3) ^ w‖ = _
    rw [norm_mul, norm_algMap_eq, show ‖(psCoeff w F : ℚ_[3])‖ = 1 from hcw_norm,
      one_mul, norm_pow]
  have htw_gt : (3 : ℝ)⁻¹ < ‖(t : AlgCl3)‖ ^ w := by
    rw [htn, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (3 : ℝ)⁻¹ = (3 : ℝ) ^ (-(1 : ℝ)) by norm_num]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have hpos : (0 : ℝ) < 2 * (3 : ℝ) ^ n := by positivity
    have hw_r : (w : ℝ) < 2 * (3 : ℝ) ^ n := by exact_mod_cast hw_lt_deg
    rw [neg_div, neg_mul, neg_lt_neg_iff, one_div_mul_eq_div, div_lt_one hpos]
    exact hw_r
  have hhead : ‖∑ k ∈ Finset.range w, f k‖ ≤ (3 : ℝ)⁻¹ := by
    have hterm : ∀ k ∈ Finset.range w, ‖f k‖ ≤ (3 : ℝ)⁻¹ := fun k hk => by
      have hd : (3 : ℤ_[3]) ^ 1 ∣ psCoeff k F := by
        rw [pow_one]; exact hw_lt k (Finset.mem_range.mp hk)
      have hn : ‖psCoeff k F‖ ≤ (3 : ℝ)⁻¹ := by
        simpa using padicInt_dvd_three_pow_iff_norm.mp hd
      change ‖algebraMap ℚ_[3] AlgCl3 (psCoeff k F : ℚ_[3]) * (t : AlgCl3) ^ k‖ ≤ _
      rw [norm_mul, norm_algMap_eq, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (norm_pi3_lt_one n).le)).trans hn
    have hfin : ∀ S : Finset ℕ, (∀ k ∈ S, ‖f k‖ ≤ (3 : ℝ)⁻¹) →
        ‖∑ k ∈ S, f k‖ ≤ (3 : ℝ)⁻¹ := by
      intro S
      refine Finset.induction_on S (fun _ => by norm_num) fun k S hkS ih hS => ?_
      rw [Finset.sum_insert hkS]
      exact (ultrametric_alg _ _).trans (max_le (hS k (Finset.mem_insert_self k S))
        (ih fun m hm => hS m (Finset.mem_insert_of_mem hm)))
    exact hfin _ hterm
  have htail : ‖∑' j : ℕ, f (j + (w + 1))‖ ≤ ‖(t : AlgCl3)‖ ^ (w + 1) :=
    ultrametric_norm_tsum_le (hsf.comp_injective (add_left_injective (w + 1)))
      (by positivity) fun j =>
        (evalPS_term_norm_le F (j + (w + 1))).trans
          (pow_le_pow_of_le_one (norm_nonneg _) (norm_pi3_lt_one n).le (by omega))
  have htw1_lt : ‖(t : AlgCl3)‖ ^ (w + 1) < ‖(t : AlgCl3)‖ ^ w := by
    have htpos : 0 < ‖(t : AlgCl3)‖ := by rw [htn]; positivity
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos htpos w) (norm_pi3_lt_one n)
  set rest : Kcyc (n + 1) := (∑ k ∈ Finset.range w, f k) + ∑' j : ℕ, f (j + (w + 1))
  have hrest_lt : ‖(rest : AlgCl3)‖ < ‖(f w : AlgCl3)‖ := by
    change ‖rest‖ < ‖f w‖
    rw [hfw]
    exact (ultrametric_alg _ _).trans_lt
      (max_lt (hhead.trans_lt htw_gt) (htail.trans_lt htw1_lt))
  have h0 : ‖(f w : AlgCl3) + (rest : AlgCl3)‖ = 0 := by
    have he := congr_arg norm (hev n)
    rwa [norm_zero, hsplit] at he
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hrest_lt),
    max_eq_left hrest_lt.le] at h0
  change ‖f w‖ = 0 at h0
  rw [hfw] at h0
  have htpos : 0 < ‖(t : AlgCl3)‖ ^ w := pow_pos (by rw [htn]; positivity) w
  linarith

lemma powerSeries_eq_zero_of_eval_pi3_zero {F : PowerSeries ℤ_[3]}
    (hev : ∀ n : ℕ, evalPS (Kcyc (n + 1)) ⟨pi3 n, pi3_mem_Kcyc_succ n⟩
      (norm_pi3_elem_lt_one n) F = 0) : F = 0 := by
  classical
  by_contra hF
  have hex_k : ∃ k : ℕ, psCoeff k F ≠ 0 := by
    by_contra hall; push Not at hall
    exact hF (PowerSeries.ext hall)
  obtain ⟨k₀, hk₀⟩ := hex_k
  have hex_e : ∃ e : ℕ, ∃ k : ℕ, ¬ (3 : ℤ_[3]) ^ (e + 1) ∣ psCoeff k F := by
    have hpos : 0 < ‖psCoeff k₀ F‖ := norm_pos_iff.mpr hk₀
    obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (3 : ℝ)⁻¹ < 1)
    refine ⟨e, k₀, fun hd => ?_⟩
    have hn := padicInt_dvd_three_pow_iff_norm.mp (dvd_trans (pow_dvd_pow 3 (Nat.le_succ e)) hd)
    have hlt : (3 : ℝ) ^ (-(e : ℤ)) < ‖psCoeff k₀ F‖ := by rwa [← inv_three_pow_eq_zpow]
    linarith
  set e := Nat.find hex_e with he_def
  obtain ⟨k₁, hk₁⟩ := Nat.find_spec hex_e
  have hdvd_all : ∀ k : ℕ, (3 : ℤ_[3]) ^ e ∣ psCoeff k F := fun k => by
    rcases eq_or_ne e 0 with he0 | he0
    · rw [he0]; simp
    · obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero he0
      have hlt : e' < Nat.find hex_e := by omega
      have hmin := Nat.find_min hex_e hlt
      push Not at hmin
      rw [he']
      exact hmin k
  choose g hg using hdvd_all
  let G : PowerSeries ℤ_[3] := PowerSeries.mk g
  have hFG : F = PowerSeries.C ((3 : ℤ_[3]) ^ e) * G :=
    PowerSeries.ext fun k => by
      have hr : psCoeff k (PowerSeries.C ((3 : ℤ_[3]) ^ e) * G) = (3 : ℤ_[3]) ^ e * g k := by
        rw [psCoeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      exact (hg k).trans hr.symm
  have hG_mod : ∃ k : ℕ, ¬ (3 : ℤ_[3]) ∣ psCoeff k G := ⟨k₁, fun hd => hk₁ (by
    rw [hg k₁, pow_succ]
    exact mul_dvd_mul_left _ (by simpa [psCoeff, G] using hd))⟩
  have hG_ev : ∀ n : ℕ, evalPS (Kcyc (n + 1)) ⟨pi3 n, pi3_mem_Kcyc_succ n⟩
      (norm_pi3_elem_lt_one n) G = 0 := fun n => by
    let ev := evalPS (Kcyc (n + 1)) ⟨pi3 n, pi3_mem_Kcyc_succ n⟩ (norm_pi3_elem_lt_one n)
    have h0 : ev F = 0 := hev n
    rw [hFG, map_mul] at h0
    have hc_ne : ev (PowerSeries.C ((3 : ℤ_[3]) ^ e)) ≠ 0 := by
      have hce : ev (PowerSeries.C ((3 : ℤ_[3]) ^ e)) =
          algebraMap ℚ_[3] (Kcyc (n + 1)) ((3 : ℚ_[3]) ^ e) := by
        change ∑' k : ℕ, _ = _
        rw [tsum_eq_single 0]
        · have hc0 : psCoeff 0 (PowerSeries.C ((3 : ℤ_[3]) ^ e)) = (3 : ℤ_[3]) ^ e := by
            rw [psCoeff, PowerSeries.coeff_zero_C]
          rw [hc0, pow_zero, mul_one]; push_cast; rfl
        · intro k hk
          have hck : psCoeff k (PowerSeries.C ((3 : ℤ_[3]) ^ e)) = 0 := by
            rw [psCoeff, PowerSeries.coeff_C, if_neg hk]
          rw [hck, PadicInt.coe_zero, map_zero, zero_mul]
      rw [hce]
      intro hz
      have h30 : (3 : ℚ_[3]) ^ e = 0 :=
        (map_eq_zero_iff _ (algebraMap ℚ_[3] (Kcyc (n + 1))).injective).mp hz
      exact pow_ne_zero e (by norm_num : (3 : ℚ_[3]) ≠ 0) h30
    exact (mul_eq_zero.mp h0).resolve_left hc_ne
  exact powerSeries_eq_zero_of_eval_pi3_zero_mod3 hG_mod hG_ev

/-! ### Part 4A: Finiteness of continuous `𝔽_3`-characters of `Gal(ℚbar_3 / ℚ_3)` -/

structure ContZ3Char (L : IntermediateField ℚ_[3] AlgCl3) where
  toFun : Gal3 L → ZMod 3
  map_one : toFun 1 = 0
  map_mul : ∀ g h : Gal3 L, toFun (g * h) = toFun g + toFun h
  isOpen_ker : IsOpen {g : Gal3 L | toFun g = 0}

lemma contZ3Char_ext {L : IntermediateField ℚ_[3] AlgCl3} {ψ₁ ψ₂ : ContZ3Char L}
    (h : ∀ g : Gal3 L, ψ₁.toFun g = ψ₂.toFun g) : ψ₁ = ψ₂ := by
  cases ψ₁; cases ψ₂; simp only [ContZ3Char.mk.injEq]; funext g; exact h g

lemma contZ3Char_inv {L : IntermediateField ℚ_[3] AlgCl3} (ψ : ContZ3Char L) (g : Gal3 L) :
    ψ.toFun g⁻¹ = -ψ.toFun g := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← ψ.map_mul, inv_mul_cancel, ψ.map_one]

def contZ3Ker {L : IntermediateField ℚ_[3] AlgCl3} (ψ : ContZ3Char L) : Subgroup (Gal3 L) where
  carrier := {g | ψ.toFun g = 0}
  one_mem' := ψ.map_one
  mul_mem' {a b} ha hb := by change ψ.toFun (a * b) = 0; rw [ψ.map_mul, ha, hb, add_zero]
  inv_mem' {a} ha := by change ψ.toFun a⁻¹ = 0; rw [contZ3Char_inv, ha, neg_zero]

lemma contZ3Ker_conj {L : IntermediateField ℚ_[3] AlgCl3} (ψ : ContZ3Char L)
    (g h : Gal3 L) (hh : h ∈ contZ3Ker ψ) : g * h * g⁻¹ ∈ contZ3Ker ψ := by
  change ψ.toFun (g * h * g⁻¹) = 0
  have hh0 : ψ.toFun h = 0 := hh
  rw [ψ.map_mul, ψ.map_mul, hh0, add_zero, contZ3Char_inv, add_neg_cancel]

lemma isOpen_of_one_nhds_sub {L : IntermediateField ℚ_[3] AlgCl3} (H : Subgroup (Gal3 L))
    (h1 : (H : Set (Gal3 L)) ∈ nhds (1 : Gal3 L)) : IsOpen (H : Set (Gal3 L)) := by
  rw [isOpen_iff_mem_nhds]
  intro g₀ hg₀
  have hcont : Continuous (fun g : Gal3 L => g₀⁻¹ * g) := continuous_const.mul continuous_id
  have hpre : (fun g : Gal3 L => g₀⁻¹ * g) ⁻¹' (H : Set (Gal3 L)) ∈ nhds g₀ :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using h1)
  refine Filter.mem_of_superset hpre fun g hg => ?_
  have : g₀ * (g₀⁻¹ * g) ∈ H := H.mul_mem hg₀ hg
  simpa using this

noncomputable def galK1toBot : Gal3 (Kcyc 1) →* G3 where
  toFun g :=
    let _ : Algebra (⊥ : IntermediateField ℚ_[3] AlgCl3) (Kcyc 1) :=
      (IntermediateField.inclusion bot_le).toAlgebra
    let _ : IsScalarTower (⊥ : IntermediateField ℚ_[3] AlgCl3) (Kcyc 1) AlgCl3 :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    g.restrictScalars (⊥ : IntermediateField ℚ_[3] AlgCl3)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma continuous_at_one_galK1toBot {U : Set G3} (hU : U ∈ nhds (1 : G3)) :
    galK1toBot ⁻¹' U ∈ nhds (1 : Gal3 (Kcyc 1)) := by
  rw [krullTopology_mem_nhds_one_iff (⊥ : IntermediateField ℚ_[3] AlgCl3) AlgCl3] at hU
  obtain ⟨E, hEfd, hEU⟩ := hU
  have _ := hEfd
  let b := Module.finBasis (⊥ : IntermediateField ℚ_[3] AlgCl3) E
  let E1 : IntermediateField (Kcyc 1) AlgCl3 :=
    IntermediateField.adjoin (Kcyc 1) (Set.range fun i => (b i : AlgCl3))
  have _ : FiniteDimensional (Kcyc 1) E1 :=
    IntermediateField.finiteDimensional_adjoin fun z _ =>
      Algebra.IsIntegral.isIntegral z
  refine Filter.mem_of_superset
    (E1.fixingSubgroup_isOpen.mem_nhds E1.fixingSubgroup.one_mem) fun g hg => hEU fun y => ?_
  have hy_rep : y = ∑ i, b.repr y i • b i := (b.sum_repr y).symm
  have hy_mem : y.1 ∈ E1 := by
    have hv : y.1 = ∑ i, ((b.repr y i : (⊥ : IntermediateField ℚ_[3] AlgCl3)) : AlgCl3) *
        (b i : AlgCl3) := by
      have h1 := congr_arg (fun z : E => (z : AlgCl3)) hy_rep
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1
    rw [hv]
    refine sum_mem fun i _ => mul_mem ?_
      (IntermediateField.subset_adjoin (Kcyc 1) _ ⟨i, rfl⟩)
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (b.repr y i).2
    rw [← hq]; exact E1.algebraMap_mem (algebraMap ℚ_[3] (Kcyc 1) q)
  exact hg ⟨y.1, hy_mem⟩

noncomputable def resContZ3Char (ψ : ContZ3Char ⊥) : ContZ3Char (Kcyc 1) where
  toFun g := ψ.toFun (galK1toBot g)
  map_one := by rw [map_one, ψ.map_one]
  map_mul g h := by rw [map_mul, ψ.map_mul]
  isOpen_ker := by
    let H : Subgroup (Gal3 (Kcyc 1)) := (contZ3Ker ψ).comap galK1toBot
    exact isOpen_of_one_nhds_sub H
      (continuous_at_one_galK1toBot (ψ.isOpen_ker.mem_nhds ψ.map_one))

lemma resContZ3Char_injective : Function.Injective resContZ3Char := by
  intro ψ₁ ψ₂ heq
  refine contZ3Char_ext fun g => ?_
  have hsq_z : (g * g) (zeta3 1) = zeta3 1 := by
    have h1 := chi3ModNat_spec g 1
    have hlt : chi3ModNat g 1 < 3 := by simpa using chi3ModNat_lt g 1
    rcases (show chi3ModNat g 1 = 0 ∨ chi3ModNat g 1 = 1 ∨ chi3ModNat g 1 = 2 by omega) with
      hc | hc | hc
    · exfalso
      rw [hc, pow_zero] at h1
      have : g (zeta3 1) = g 1 := by rw [h1, map_one]
      exact zeta3_one_prim.ne_one (by omega) (g.injective this)
    · change g (g (zeta3 1)) = zeta3 1; rw [h1, hc, pow_one, h1, hc, pow_one]
    · change g (g (zeta3 1)) = zeta3 1
      rw [h1, hc, map_pow, h1, hc, ← pow_mul,
        show 2 * 2 = 3 + 1 by norm_num, pow_add, zeta3_one_prim.pow_eq_one, one_mul, pow_one]
  have hsq_fix : ∀ y ∈ Kcyc 1, (g * g) y = y := by
    let φ : Kcyc 1 →ₐ[ℚ_[3]] AlgCl3 := {
      toFun := fun y => (g * g) y.1
      map_one' := map_one _
      map_mul' := fun x y => map_mul (g * g) x.1 y.1
      map_zero' := map_zero _
      map_add' := fun x y => map_add (g * g) x.1 y.1
      commutes' := fun q =>
        (g * g).commutes (algebraMap ℚ_[3] (⊥ : IntermediateField ℚ_[3] AlgCl3) q) }
    have hφ : φ = (Kcyc 1).val := algHom_Kcyc_ext hsq_z
    exact fun y hy => congr_arg (fun f : Kcyc 1 →ₐ[ℚ_[3]] AlgCl3 => f ⟨y, hy⟩) hφ
  let g1 : Gal3 (Kcyc 1) := { (g * g).toRingEquiv with commutes' := fun y => hsq_fix y.1 y.2 }
  have hgg : galK1toBot g1 = g * g := by ext; rfl
  have hres : ψ₁.toFun (g * g) = ψ₂.toFun (g * g) := by
    rw [← hgg]; exact congr_arg (fun c : ContZ3Char (Kcyc 1) => c.toFun g1) heq
  rw [ψ₁.map_mul, ψ₂.map_mul] at hres
  have h2 : (2 : ZMod 3) * (ψ₁.toFun g - ψ₂.toFun g) = 0 := by
    have : ψ₁.toFun g + ψ₁.toFun g - (ψ₂.toFun g + ψ₂.toFun g) = 0 := sub_eq_zero.mpr hres
    linear_combination this
  have hmul := congr_arg ((2 : ZMod 3) * ·) h2
  rw [← mul_assoc, zmod3_two_mul_two, one_mul, mul_zero] at hmul
  exact sub_eq_zero.mp hmul

lemma zeta3_one_sum_zero : 1 + zeta3 1 + zeta3 1 ^ 2 = 0 := by
  have h := aeval_phi3Poly_zeta3 0
  simp only [phi3Poly, pow_zero, pow_one, map_add, map_pow, map_one, Polynomial.aeval_X] at h
  linear_combination h

lemma kummer_eigen_Kcyc1 (ψ : ContZ3Char (Kcyc 1)) :
    ∃ α : AlgCl3, α ≠ 0 ∧ ∀ g : Gal3 (Kcyc 1), g α = zeta3 1 ^ (ψ.toFun g).val * α := by
  by_cases htriv : ∀ g : Gal3 (Kcyc 1), ψ.toFun g = 0
  · exact ⟨1, one_ne_zero, fun g => by rw [htriv g, ZMod.val_zero, pow_zero, one_mul, map_one]⟩
  · push Not at htriv
    obtain ⟨g₀, hg₀⟩ := htriv
    have hex_τ : ∃ τ : Gal3 (Kcyc 1), ψ.toFun τ = 1 := by
      rcases zmod3_unit_eq _ hg₀ with h1 | h2
      · exact ⟨g₀, h1⟩
      · refine ⟨g₀ * g₀, ?_⟩
        rw [ψ.map_mul, h2]
        have : (2 : ZMod 3) + 2 = (2 : ZMod 3) * 2 := by ring
        rw [this, zmod3_two_mul_two]
    obtain ⟨τ, hτ⟩ := hex_τ
    have _ : Normal (Kcyc 1) AlgCl3 := Normal.tower_top_of_normal ℚ_[3] (Kcyc 1) AlgCl3
    have _ : IsGalois (Kcyc 1) AlgCl3 := IsGalois.mk
    let Hc : ClosedSubgroup (Gal3 (Kcyc 1)) :=
      { toSubgroup := contZ3Ker ψ
        isClosed' := (contZ3Ker ψ).isClosed_of_isOpen ψ.isOpen_ker }
    have hfix_eq : (IntermediateField.fixedField (contZ3Ker ψ)).fixingSubgroup = contZ3Ker ψ :=
      InfiniteGalois.fixingSubgroup_fixedField Hc
    have hτ_not : τ ∉ (IntermediateField.fixedField (contZ3Ker ψ)).fixingSubgroup := by
      rw [hfix_eq]; change ψ.toFun τ ≠ 0; rw [hτ]; exact one_ne_zero
    have hex_y : ∃ y : AlgCl3, (∀ h ∈ contZ3Ker ψ, h y = y) ∧ τ y ≠ y := by
      by_contra hall; push Not at hall
      exact hτ_not fun y => hall y.1 fun h hh => y.2 ⟨h, hh⟩
    obtain ⟨y, hy_fix, hy_ne⟩ := hex_y
    set ω := zeta3 1
    have hω3 : ω ^ 3 = 1 := zeta3_pow_eq_one 1
    have hω_fix : ∀ g : Gal3 (Kcyc 1), g ω = ω := fun g =>
      g.commutes ⟨ω, IntermediateField.mem_adjoin_simple_self _ _⟩
    have hτ3_ker : τ * (τ * τ) ∈ contZ3Ker ψ := by
      change ψ.toFun (τ * (τ * τ)) = 0
      rw [ψ.map_mul, ψ.map_mul, hτ]
      have : (1 : ZMod 3) + (1 + 1) = ((3 : ℕ) : ZMod 3) := by norm_num
      rw [this, CharP.cast_eq_zero]
    have hτ3y : τ (τ (τ y)) = y := hy_fix _ hτ3_ker
    set α₁ : AlgCl3 := y + ω ^ 2 * τ y + ω * τ (τ y)
    set α₂ : AlgCl3 := y + ω * τ y + ω ^ 2 * τ (τ y)
    have hτα₁ : τ α₁ = ω * α₁ := by
      simp only [α₁, map_add, map_mul, map_pow, hω_fix, hτ3y]
      linear_combination -(τ y) * hω3
    have hτα₂ : τ (α₂ ^ 2) = ω * α₂ ^ 2 := by
      have h1 : τ α₂ = ω ^ 2 * α₂ := by
        simp only [α₂, map_add, map_mul, map_pow, hω_fix, hτ3y]
        linear_combination -(τ y) * hω3 - ω * (τ (τ y)) * hω3
      rw [map_pow, h1, mul_pow, ← pow_mul, show 2 * 2 = 3 + 1 by norm_num,
        pow_add, hω3, one_mul, pow_one]
    have hker_τ : ∀ h ∈ contZ3Ker ψ, h (τ y) = τ y ∧ h (τ (τ y)) = τ (τ y) := fun h hh => by
      have h1 : τ⁻¹ * h * τ ∈ contZ3Ker ψ := by
        simpa using contZ3Ker_conj ψ τ⁻¹ h hh
      have h2 : τ⁻¹ * (τ⁻¹ * h * τ) * τ ∈ contZ3Ker ψ := by
        simpa using contZ3Ker_conj ψ τ⁻¹ _ h1
      refine ⟨?_, ?_⟩
      · have := congr_arg τ (hy_fix _ h1)
        change τ (τ⁻¹ (h (τ y))) = τ y at this
        simpa using this
      · have := congr_arg (fun z => τ (τ z)) (hy_fix _ h2)
        change τ (τ (τ⁻¹ (τ⁻¹ (h (τ (τ y)))))) = τ (τ y) at this
        simpa using this
    have hker_α₁ : ∀ h ∈ contZ3Ker ψ, h α₁ = α₁ := fun h hh => by
      simp only [α₁, map_add, map_mul, map_pow, hω_fix, hy_fix h hh,
        (hker_τ h hh).1, (hker_τ h hh).2]
    have hker_α₂ : ∀ h ∈ contZ3Ker ψ, h (α₂ ^ 2) = α₂ ^ 2 := fun h hh => by
      simp only [α₂, map_pow, map_add, map_mul, hω_fix, hy_fix h hh,
        (hker_τ h hh).1, (hker_τ h hh).2]
    have hne : α₁ ≠ 0 ∨ α₂ ^ 2 ≠ 0 := by
      by_cases h1 : α₁ = 0
      · right
        refine pow_ne_zero 2 fun h2 => hy_ne ?_
        have hdiff : α₁ - ω * α₂ = (1 - ω) * (y - τ (τ y)) := by
          simp only [α₁, α₂]
          linear_combination -(τ (τ y)) * hω3
        rw [h1, h2, mul_zero, sub_zero] at hdiff
        have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr (zeta3_one_prim.ne_one (by omega)).symm
        have hy2 : τ (τ y) = y :=
          (sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left h1ω)).symm
        have h3 := congr_arg τ hy2
        rw [hτ3y] at h3
        exact h3.symm
      · exact Or.inl h1
    have hfinish : ∀ α : AlgCl3, α ≠ 0 → τ α = ω * α → (∀ h ∈ contZ3Ker ψ, h α = α) →
        ∀ g : Gal3 (Kcyc 1), g α = ω ^ (ψ.toFun g).val * α := by
      intro α _ hτα hka g
      set r := (ψ.toFun g).val
      have hpow_ψ : ∀ k : ℕ, ψ.toFun (τ ^ k) = (k : ZMod 3) := fun k => by
        induction k with
        | zero => rw [pow_zero, ψ.map_one, Nat.cast_zero]
        | succ k ih => rw [pow_succ, ψ.map_mul, ih, hτ, Nat.cast_add, Nat.cast_one]
      have hpow_α : ∀ k : ℕ, (τ ^ k) α = ω ^ k * α := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          change (τ ^ k) (τ α) = _
          rw [hτα, map_mul, hω_fix, ih, ← mul_assoc, ← pow_succ']
      have hmem : (τ ^ r)⁻¹ * g ∈ contZ3Ker ψ := by
        change ψ.toFun ((τ ^ r)⁻¹ * g) = 0
        rw [ψ.map_mul, contZ3Char_inv, hpow_ψ, ZMod.natCast_zmod_val, neg_add_cancel]
      have hdecomp : g = τ ^ r * ((τ ^ r)⁻¹ * g) := by group
      conv_lhs => rw [hdecomp]
      change (τ ^ r) (((τ ^ r)⁻¹ * g) α) = _
      rw [hka _ hmem, hpow_α]
    rcases hne with h1 | h2
    · exact ⟨α₁, h1, hfinish α₁ h1 hτα₁ hker_α₁⟩
    · exact ⟨α₂ ^ 2, h2, hfinish (α₂ ^ 2) h2 hτα₂ hker_α₂⟩

noncomputable def cubeSubgroupK1 : Subgroup (Kcyc 1)ˣ where
  carrier := {u | ∃ v : (Kcyc 1)ˣ, v ^ 3 = u}
  one_mem' := ⟨1, one_pow 3⟩
  mul_mem' := by rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩; exact ⟨v₁ * v₂, mul_pow _ _ _⟩
  inv_mem' := by rintro _ ⟨v, rfl⟩; exact ⟨v⁻¹, inv_pow _ _⟩

instance cubeSubgroupK1_normal : cubeSubgroupK1.Normal :=
  ⟨fun u hu g => by simpa [mul_comm, mul_left_comm] using hu⟩

lemma kummer_injective :
    ∃ f : ContZ3Char (Kcyc 1) → (Kcyc 1)ˣ ⧸ cubeSubgroupK1, Function.Injective f := by
  have hunit : ∀ ψ : ContZ3Char (Kcyc 1),
      ∃ (α : AlgCl3) (u : (Kcyc 1)ˣ), α ≠ 0 ∧
        (∀ g : Gal3 (Kcyc 1), g α = zeta3 1 ^ (ψ.toFun g).val * α) ∧
        ((u : Kcyc 1) : AlgCl3) = α ^ 3 := fun ψ => by
    obtain ⟨α, hα0, hα⟩ := kummer_eigen_Kcyc1 ψ
    have hfix3 : ∀ g : Gal3 (Kcyc 1), ‖g (α ^ 3) - α ^ 3‖ ≤ 0 := fun g => by
      have hg3 : g (α ^ 3) = α ^ 3 := by
        rw [map_pow, hα g, mul_pow, ← pow_mul, mul_comm _ 3, pow_mul,
          zeta3_one_prim.pow_eq_one, one_pow, one_mul]
      rw [hg3, sub_self, norm_zero]
    obtain ⟨a, ha, hdist⟩ := ax_lemma_nine (Kcyc 1) (α ^ 3) le_rfl hfix3
    rw [mul_zero] at hdist
    have ha_eq : a = α ^ 3 := (sub_eq_zero.mp (norm_le_zero_iff.mp hdist)).symm
    have hmem : α ^ 3 ∈ Kcyc 1 := ha_eq ▸ ha
    have hne : (⟨α ^ 3, hmem⟩ : Kcyc 1) ≠ 0 := fun h =>
      pow_ne_zero 3 hα0 (congr_arg Subtype.val h)
    exact ⟨α, Units.mk0 ⟨α ^ 3, hmem⟩ hne, hα0, hα, rfl⟩
  choose αf uf hα0 hαeig hu_eq using hunit
  refine ⟨fun ψ => QuotientGroup.mk (uf ψ), fun ψ₁ ψ₂ heq => ?_⟩
  rw [QuotientGroup.eq] at heq
  obtain ⟨c, hc⟩ := heq
  have hc_alg : (((c : Kcyc 1) : AlgCl3)) ^ 3 * αf ψ₁ ^ 3 = αf ψ₂ ^ 3 := by
    have h1 := congr_arg (fun w : (Kcyc 1)ˣ => ((w : Kcyc 1) : AlgCl3)) hc
    change ((c : Kcyc 1) : AlgCl3) ^ 3 =
      (((uf ψ₁)⁻¹ : (Kcyc 1)ˣ) : Kcyc 1).1 * ((uf ψ₂ : Kcyc 1) : AlgCl3) at h1
    have hinv : (((uf ψ₁)⁻¹ : (Kcyc 1)ˣ) : Kcyc 1).1 * (αf ψ₁ ^ 3) = 1 := by
      rw [← hu_eq ψ₁]
      exact congr_arg (fun w : Kcyc 1 => (w : AlgCl3)) (uf ψ₁).inv_mul
    rw [hu_eq ψ₂] at h1
    calc ((c : Kcyc 1) : AlgCl3) ^ 3 * αf ψ₁ ^ 3
        = (((uf ψ₁)⁻¹ : (Kcyc 1)ˣ) : Kcyc 1).1 * αf ψ₂ ^ 3 * αf ψ₁ ^ 3 := by rw [h1]
      _ = ((((uf ψ₁)⁻¹ : (Kcyc 1)ˣ) : Kcyc 1).1 * αf ψ₁ ^ 3) * αf ψ₂ ^ 3 := by ring
      _ = αf ψ₂ ^ 3 := by rw [hinv, one_mul]
  have hc0 : ((c : Kcyc 1) : AlgCl3) ≠ 0 := fun h =>
    c.ne_zero (Subtype.ext h)
  set q : AlgCl3 := αf ψ₂ / (((c : Kcyc 1) : AlgCl3) * αf ψ₁)
  have hq3 : q ^ 3 = 1 := by
    simp only [q, div_pow, mul_pow]
    exact (div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 3 hc0) (pow_ne_zero 3 (hα0 ψ₁)))).mpr
      hc_alg.symm
  obtain ⟨j, _, hj_eq⟩ := zeta3_one_prim.eq_pow_of_pow_eq_one hq3
  have hq_mem : zeta3 1 ^ j ∈ Kcyc 1 :=
    pow_mem (IntermediateField.mem_adjoin_simple_self _ _) j
  have hα2 : αf ψ₂ = zeta3 1 ^ j * ((c : Kcyc 1) : AlgCl3) * αf ψ₁ := by
    have hd : αf ψ₂ / (((c : Kcyc 1) : AlgCl3) * αf ψ₁) = zeta3 1 ^ j := hj_eq.symm
    rw [div_eq_iff (mul_ne_zero hc0 (hα0 ψ₁))] at hd
    linear_combination hd
  refine contZ3Char_ext fun g => ?_
  have hg2 := hαeig ψ₂ g
  have hfix_qc : g (zeta3 1 ^ j * ((c : Kcyc 1) : AlgCl3)) =
      zeta3 1 ^ j * ((c : Kcyc 1) : AlgCl3) :=
    g.commutes ⟨_, mul_mem hq_mem c.1.2⟩
  have hg2' : g (αf ψ₂) = zeta3 1 ^ (ψ₁.toFun g).val * αf ψ₂ := by
    conv_lhs => rw [hα2]
    rw [map_mul, hfix_qc, hαeig ψ₁ g, hα2]; ring
  have hpow_eq : zeta3 1 ^ (ψ₂.toFun g).val = zeta3 1 ^ (ψ₁.toFun g).val :=
    mul_right_cancel₀ (hα0 ψ₂) (hg2.symm.trans hg2')
  rw [zeta3_pow_eq_iff 1, ZMod.natCast_eq_natCast_iff', pow_one,
    Nat.mod_eq_of_lt (ψ₂.toFun g).val_lt, Nat.mod_eq_of_lt (ψ₁.toFun g).val_lt] at hpow_eq
  exact (ZMod.val_injective 3 hpow_eq).symm

lemma hensel_step_Kcyc1 (w x : Kcyc 1) (k : ℕ)
    (hx1 : ‖x - 1‖ ≤ (3 : ℝ) ^ (-(2 : ℤ)))
    (hxe : ‖x ^ 3 - w‖ ≤ (3 : ℝ) ^ (-((k : ℤ) + 3))) :
    let y : Kcyc 1 := x - (x ^ 3 - w) / (3 * x ^ 2)
    ‖y - 1‖ ≤ (3 : ℝ) ^ (-(2 : ℤ)) ∧
      ‖y ^ 3 - w‖ ≤ (3 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 3)) ∧
      ‖y - x‖ ≤ (3 : ℝ) ^ (-((k : ℤ) + 2)) := by
  have hnorm3 : ‖(3 : Kcyc 1)‖ = (3 : ℝ)⁻¹ := by
    have h3 : ‖(3 : Kcyc 1)‖ = ‖algebraMap ℚ_[3] AlgCl3 3‖ := by
      change ‖(3 : AlgCl3)‖ = _; rw [← map_ofNat (algebraMap ℚ_[3] AlgCl3) 3]
    rw [h3, norm_algMap_eq]; exact Padic.norm_p (p := 3)
  have hxn : ‖x‖ = 1 := by
    have hlt : ‖x - 1‖ < ‖(1 : Kcyc 1)‖ := by rw [norm_one]; exact hx1.trans_lt (by norm_num)
    have hsp : x = 1 + (x - 1) := by ring
    rw [hsp, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
      max_eq_left hlt.le, norm_one]
  have hden : ‖(3 * x ^ 2 : Kcyc 1)‖ = (3 : ℝ)⁻¹ := by
    rw [norm_mul, hnorm3, norm_pow, hxn, one_pow, mul_one]
  have hden_ne : (3 * x ^ 2 : Kcyc 1) ≠ 0 := fun h => by
    rw [h, norm_zero] at hden
    exact absurd hden (by norm_num)
  set δ : Kcyc 1 := -((x ^ 3 - w) / (3 * x ^ 2))
  have hδn : ‖δ‖ ≤ (3 : ℝ) ^ (-((k : ℤ) + 2)) := by
    rw [norm_neg, norm_div, hden, div_inv_eq_mul]
    have hexp : -((k : ℤ) + 3) + 1 = -((k : ℤ) + 2) := by omega
    calc ‖x ^ 3 - w‖ * 3
        ≤ (3 : ℝ) ^ (-((k : ℤ) + 3)) * (3 : ℝ) ^ (1 : ℤ) := by
          rw [zpow_one]; exact mul_le_mul_of_nonneg_right hxe (by norm_num)
      _ = (3 : ℝ) ^ (-((k : ℤ) + 2)) := by
          rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), hexp]
  intro y
  have hy : y = x + δ := by simp only [y, δ, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · have hsp : y - 1 = (x - 1) + δ := by rw [hy]; ring
    rw [hsp]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hx1 (hδn.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))))
  · have hid : y ^ 3 - w = 3 * x * δ ^ 2 + δ ^ 3 := by
      have hmul : 3 * x ^ 2 * δ = -(x ^ 3 - w) := by
        simp only [δ, mul_neg]; exact congr_arg Neg.neg (mul_div_cancel₀ _ hden_ne)
      rw [hy]; linear_combination hmul
    rw [hid]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_mul, hnorm3, hxn, mul_one, norm_pow]
      calc (3 : ℝ)⁻¹ * ‖δ‖ ^ 2
          ≤ (3 : ℝ) ^ (-(1 : ℤ)) * ((3 : ℝ) ^ (-((k : ℤ) + 2))) ^ 2 := by
            rw [zpow_neg_one]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδn 2) (by positivity)
        _ = (3 : ℝ) ^ (-(1 : ℤ) + 2 * (-((k : ℤ) + 2))) := by
            rw [← zpow_natCast ((3 : ℝ) ^ _), ← zpow_mul,
              ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
            congr 1; ring
        _ ≤ (3 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 3)) :=
            zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    · rw [norm_pow]
      calc ‖δ‖ ^ 3
          ≤ ((3 : ℝ) ^ (-((k : ℤ) + 2))) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hδn 3
        _ = (3 : ℝ) ^ (3 * (-((k : ℤ) + 2))) := by
            rw [← zpow_natCast ((3 : ℝ) ^ _), ← zpow_mul]; congr 1; ring
        _ ≤ (3 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 3)) :=
            zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  · have hsp : y - x = δ := by rw [hy]; ring
    rw [hsp]; exact hδn

noncomputable def henselSeqK1 (w : Kcyc 1) : ℕ → Kcyc 1
  | 0 => 1
  | k + 1 => henselSeqK1 w k - (henselSeqK1 w k ^ 3 - w) / (3 * henselSeqK1 w k ^ 2)

lemma hensel_cube_Kcyc1 (w : Kcyc 1) (hw : ‖(w : AlgCl3) - 1‖ ≤ (3 : ℝ) ^ (-(3 : ℤ))) :
    ∃ v : Kcyc 1, v ^ 3 = w := by
  have _ : CompleteSpace (Kcyc 1) := FiniteDimensional.complete ℚ_[3] (Kcyc 1)
  have hinv : ∀ k : ℕ,
      ‖henselSeqK1 w k - 1‖ ≤ (3 : ℝ) ^ (-(2 : ℤ)) ∧
        ‖henselSeqK1 w k ^ 3 - w‖ ≤ (3 : ℝ) ^ (-((k : ℤ) + 3)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [henselSeqK1, sub_self, norm_zero]; positivity, ?_⟩
      rw [henselSeqK1, one_pow, norm_sub_rev, Nat.cast_zero, zero_add]
      exact hw
    | succ k ih =>
      have hs := hensel_step_Kcyc1 w (henselSeqK1 w k) k ih.1 ih.2
      exact ⟨hs.1, hs.2.1⟩
  have hstep_le : ∀ k : ℕ,
      ‖henselSeqK1 w (k + 1) - henselSeqK1 w k‖ ≤ (3 : ℝ) ^ (-((k : ℤ) + 2)) :=
    fun k => (hensel_step_Kcyc1 w (henselSeqK1 w k) k (hinv k).1 (hinv k).2).2.2
  have hcau : CauchySeq (henselSeqK1 w) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 : ℝ)⁻¹ < 1)
    have hdist_add : ∀ k d : ℕ,
        ‖henselSeqK1 w (k + d) - henselSeqK1 w k‖ ≤ (3 : ℝ) ^ (-(k : ℤ)) := fun k d => by
      induction d with
      | zero => rw [Nat.add_zero, sub_self, norm_zero]; positivity
      | succ d ihd =>
        have hsp : henselSeqK1 w (k + (d + 1)) - henselSeqK1 w k =
            (henselSeqK1 w (k + d + 1) - henselSeqK1 w (k + d)) +
              (henselSeqK1 w (k + d) - henselSeqK1 w k) := by
          rw [show k + (d + 1) = k + d + 1 by omega]; ring
        rw [hsp]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ((hstep_le (k + d)).trans
            (zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)))
            ihd)
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hleK : ‖henselSeqK1 w m - henselSeqK1 w n‖ ≤ (3 : ℝ) ^ (-(K : ℤ)) := by
      rcases le_total n m with h | h
      · have h1 := hdist_add n (m - n)
        rw [Nat.add_sub_cancel' h] at h1
        exact h1.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      · rw [norm_sub_rev]
        have h1 := hdist_add m (n - m)
        rw [Nat.add_sub_cancel' h] at h1
        exact h1.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    exact hleK.trans_lt (by rwa [zpow_neg, zpow_natCast, ← inv_pow])
  obtain ⟨vlim, hvlim⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨vlim, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))⟩
  have htend1 : Filter.Tendsto (fun k : ℕ => ‖henselSeqK1 w k ^ 3 - w‖)
      Filter.atTop (nhds ‖vlim ^ 3 - w‖) :=
    ((hvlim.pow 3).sub tendsto_const_nhds).norm
  have htend0 : Filter.Tendsto (fun k : ℕ => (3 : ℝ) ^ (-((k : ℤ) + 3)))
      Filter.atTop (nhds 0) := by
    have hfn : (fun k : ℕ => (3 : ℝ) ^ (-((k : ℤ) + 3))) =
        fun k : ℕ => (3 : ℝ) ^ (-(3 : ℤ)) * ((3 : ℝ)⁻¹) ^ k := by
      ext k
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      congr 1; omega
    rw [hfn, show (0 : ℝ) = (3 : ℝ) ^ (-(3 : ℤ)) * 0 by ring]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul _
  exact le_of_tendsto_of_tendsto' htend1 htend0 fun k => (hinv k).2

lemma finite_Kcyc1_units_mod_cubes : Finite ((Kcyc 1)ˣ ⧸ cubeSubgroupK1) := by
  let πu : (Kcyc 1)ˣ := Units.mk0 ⟨pi3 0, pi3_mem_Kcyc_succ 0⟩ fun h => by
    have hn := norm_pi3 0
    rw [show pi3 0 = 0 from congr_arg Subtype.val h, norm_zero] at hn
    have : (0 : ℝ) < (3 : ℝ) ^ (-(1 : ℝ) / (2 * (3 : ℝ) ^ (0 : ℕ))) := by positivity
    linarith
  have hπn : ∀ m : ℤ, ‖(((πu ^ m : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3)‖ =
      (3 : ℝ) ^ (-(m : ℝ) / 2) := fun m => by
    have hval : (((πu ^ m : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3) = (pi3 0) ^ m := by
      rw [Units.val_zpow_eq_zpow_val]
      exact map_zpow₀ (Kcyc 1).val.toRingHom (πu : Kcyc 1) m
    rw [hval, norm_zpow, norm_pi3 0, pow_zero, mul_one, ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1; ring
  have hdecomp : ∀ z : (Kcyc 1)ˣ, ∃ (m : ℤ) (d₀ d₁ : ℤ_[3]),
      ‖(((z * πu ^ (-m) : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3)‖ = 1 ∧
      (((z * πu ^ (-m) : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3) =
        algebraMap ℚ_[3] AlgCl3 (d₀ : ℚ_[3]) +
          algebraMap ℚ_[3] AlgCl3 (d₁ : ℚ_[3]) * zeta3 1 := fun z => by
    have hex_m : ∃ m : ℤ, ‖((z : Kcyc 1) : AlgCl3)‖ = (3 : ℝ) ^ (-(m : ℝ) / 2) := by
      obtain ⟨c, hc⟩ := (mem_Kcyc_succ_iff 0 ((z : Kcyc 1) : AlgCl3)).mp z.1.2
      have hsum : ((z : Kcyc 1) : AlgCl3) =
          algebraMap ℚ_[3] AlgCl3 (c 0) + algebraMap ℚ_[3] AlgCl3 (c 1) * pi3 0 := by
        rw [hc, show 2 * 3 ^ 0 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one]
      have hq_exp : ∀ q : ℚ_[3], q ≠ 0 → ∃ v : ℤ, ‖q‖ = (3 : ℝ) ^ (-(v : ℝ)) := fun q hq =>
        ⟨q.valuation, by
          rw [Padic.norm_eq_zpow_neg_valuation hq, ← Real.rpow_intCast]; push_cast; rfl⟩
      have hmax : ‖((z : Kcyc 1) : AlgCl3)‖ = max ‖c 0‖ (‖c 1‖ * ‖pi3 0‖) := by
        refine le_antisymm ?_ (max_le ?_ ?_)
        · rw [hsum]
          refine (ultrametric_alg _ _).trans ?_
          rw [norm_algMap_eq, norm_mul, norm_algMap_eq]
        · simpa [hc] using norm_sum_pi3_ge 0 c 0 (by norm_num)
        · simpa [hc] using norm_sum_pi3_ge 0 c 1 (by norm_num)
      have hzpos : 0 < ‖((z : Kcyc 1) : AlgCl3)‖ :=
        norm_pos_iff.mpr fun h => z.ne_zero (Subtype.ext h)
      rcases le_total (‖c 1‖ * ‖pi3 0‖) ‖c 0‖ with hle | hle
      · rw [max_eq_left hle] at hmax
        have hc0 : c 0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        obtain ⟨v, hv⟩ := hq_exp (c 0) hc0
        refine ⟨2 * v, ?_⟩
        rw [hmax, hv]; congr 1; push_cast; ring
      · rw [max_eq_right hle] at hmax
        have hc1 : c 1 ≠ 0 := fun h0 => by rw [h0, norm_zero, zero_mul] at hmax; linarith
        obtain ⟨v, hv⟩ := hq_exp (c 1) hc1
        refine ⟨2 * v + 1, ?_⟩
        rw [hmax, hv, norm_pi3 0, pow_zero, mul_one,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        congr 1; push_cast; ring
    obtain ⟨m, hm⟩ := hex_m
    have hun : ‖(((z * πu ^ (-m) : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3)‖ = 1 := by
      change ‖((z : Kcyc 1) : AlgCl3) * (((πu ^ (-m) : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3)‖ = 1
      rw [norm_mul, hm, hπn (-m), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      have : -(m : ℝ) / 2 + -((-m : ℤ) : ℝ) / 2 = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    obtain ⟨b, hb⟩ := int_Kcyc_eq_sum_zeta3 0 (z * πu ^ (-m)).1.2 hun.le
    refine ⟨m, b 0, b 1, hun, ?_⟩
    rw [hb, show 2 * 3 ^ 0 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, mul_one, pow_one]
  choose mf d0f d1f hunf hrepf using hdecomp
  let bucket : (Kcyc 1)ˣ → Fin 3 × ZMod (3 ^ 3) × ZMod (3 ^ 3) := fun z =>
    (⟨(mf z % 3).toNat, by
        have h0 : 0 ≤ mf z % 3 := Int.emod_nonneg _ (by omega)
        have h1 : mf z % 3 < 3 := Int.emod_lt_of_pos _ (by omega)
        omega⟩,
      PadicInt.toZModPow 3 (d0f z), PadicInt.toZModPow 3 (d1f z))
  let rep : (Kcyc 1)ˣ ⧸ cubeSubgroupK1 → (Kcyc 1)ˣ :=
    fun q => Classical.choose (QuotientGroup.mk_surjective q)
  have hrep_spec : ∀ q, QuotientGroup.mk (rep q) = q :=
    fun q => Classical.choose_spec (QuotientGroup.mk_surjective q)
  refine Finite.of_injective (fun q => bucket (rep q)) fun q₁ q₂ hbeq => ?_
  set z₁ := rep q₁
  set z₂ := rep q₂
  have hm_mod : mf z₁ % 3 = mf z₂ % 3 := by
    have hfin : (mf z₁ % 3).toNat = (mf z₂ % 3).toNat :=
      congr_arg (fun p => p.1.1) hbeq
    have h01 : 0 ≤ mf z₁ % 3 := Int.emod_nonneg _ (by omega)
    have h02 : 0 ≤ mf z₂ % 3 := Int.emod_nonneg _ (by omega)
    omega
  have hm_dvd : (3 : ℤ) ∣ mf z₂ - mf z₁ := by omega
  obtain ⟨r, hr⟩ := hm_dvd
  have hd0 : (3 : ℤ_[3]) ^ 3 ∣ d0f z₂ - d0f z₁ :=
    padicInt_dvd_of_toZModPow_eq (congr_arg (fun p => p.2.1) hbeq).symm
  have hd1 : (3 : ℤ_[3]) ^ 3 ∣ d1f z₂ - d1f z₁ :=
    padicInt_dvd_of_toZModPow_eq (congr_arg (fun p => p.2.2) hbeq).symm
  set u₁ : (Kcyc 1)ˣ := z₁ * πu ^ (-mf z₁)
  set u₂ : (Kcyc 1)ˣ := z₂ * πu ^ (-mf z₂)
  have hdiff : ‖((u₂ : Kcyc 1) : AlgCl3) - ((u₁ : Kcyc 1) : AlgCl3)‖ ≤
      (3 : ℝ) ^ (-(3 : ℤ)) := by
    have hsp : ((u₂ : Kcyc 1) : AlgCl3) - ((u₁ : Kcyc 1) : AlgCl3) =
        algebraMap ℚ_[3] AlgCl3 (((d0f z₂ - d0f z₁ : ℤ_[3]) : ℚ_[3])) +
          algebraMap ℚ_[3] AlgCl3 (((d1f z₂ - d1f z₁ : ℤ_[3]) : ℚ_[3])) * zeta3 1 := by
      rw [hrepf z₂, hrepf z₁]; push_cast; ring
    rw [hsp]
    refine (ultrametric_alg _ _).trans (max_le ?_ ?_)
    · rw [norm_algMap_eq]; exact padicInt_dvd_three_pow_iff_norm.mp hd0
    · rw [norm_mul, norm_algMap_eq, norm_zeta3 1, mul_one]
      exact padicInt_dvd_three_pow_iff_norm.mp hd1
  have hw_le : ‖(((u₁⁻¹ * u₂ : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3) - 1‖ ≤ (3 : ℝ) ^ (-(3 : ℤ)) := by
    have h1 : (((u₁⁻¹ : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3) * ((u₁ : Kcyc 1) : AlgCl3) = 1 :=
      congr_arg (fun x : Kcyc 1 => (x : AlgCl3)) u₁.inv_mul
    have hinv_n : ‖(((u₁⁻¹ : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3)‖ = 1 := by
      have := congr_arg norm h1
      rw [norm_mul, hunf z₁, mul_one, norm_one] at this; exact this
    have hfac : (((u₁⁻¹ * u₂ : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3) - 1 =
        (((u₁⁻¹ : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3) *
          (((u₂ : Kcyc 1) : AlgCl3) - ((u₁ : Kcyc 1) : AlgCl3)) := by
      change (((u₁⁻¹ : (Kcyc 1)ˣ) : Kcyc 1) : AlgCl3) * ((u₂ : Kcyc 1) : AlgCl3) - 1 = _
      linear_combination h1
    rw [hfac, norm_mul, hinv_n, one_mul]; exact hdiff
  obtain ⟨v, hv⟩ := hensel_cube_Kcyc1 (u₁⁻¹ * u₂).1 hw_le
  have hv0 : v ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega)] at hv; exact (u₁⁻¹ * u₂).ne_zero hv.symm
  let vu : (Kcyc 1)ˣ := Units.mk0 v hv0
  have hvu3 : vu ^ 3 = u₁⁻¹ * u₂ := Units.ext hv
  have hrel : z₁⁻¹ * z₂ = (vu * πu ^ r) ^ 3 := by
    have hπr : (πu ^ r) ^ (3 : ℕ) = πu ^ (mf z₂ - mf z₁) := by
      rw [← zpow_natCast (πu ^ r) 3, ← zpow_mul, mul_comm r, hr]; rfl
    rw [mul_pow, hvu3, hπr]
    have hcomm_ab : ∀ (a b c d : (Kcyc 1)ˣ),
        (a * c⁻¹)⁻¹ * (b * d⁻¹) * (d * c⁻¹) = a⁻¹ * b := fun a b c d => by
      have h1 : (a * c⁻¹)⁻¹ = a⁻¹ * c := by rw [mul_inv_rev, inv_inv, mul_comm]
      have h2 : (b * d⁻¹) * (d * c⁻¹) = b * c⁻¹ := by
        rw [mul_assoc b, ← mul_assoc d⁻¹, inv_mul_cancel, one_mul]
      rw [h1, mul_assoc (a⁻¹ * c), h2, mul_assoc a⁻¹, mul_comm c (b * c⁻¹),
        mul_assoc b, inv_mul_cancel, mul_one]
    have hsub_z : πu ^ (mf z₂ - mf z₁) = πu ^ mf z₂ * (πu ^ mf z₁)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg]
    simp only [u₁, u₂, zpow_neg, hsub_z]
    exact (hcomm_ab z₁ z₂ (πu ^ mf z₁) (πu ^ mf z₂)).symm
  rw [← hrep_spec q₁, ← hrep_spec q₂, QuotientGroup.eq]
  exact ⟨vu * πu ^ r, hrel.symm⟩

lemma finite_contZ3Char_bot : Finite (ContZ3Char ⊥) := by
  have _ : Finite ((Kcyc 1)ˣ ⧸ cubeSubgroupK1) := finite_Kcyc1_units_mod_cubes
  obtain ⟨kf, hkf⟩ := kummer_injective
  have _ : Finite (ContZ3Char (Kcyc 1)) := Finite.of_injective kf hkf
  exact Finite.of_injective resContZ3Char resContZ3Char_injective

/-! ### Part 4B: Finite `3`-group Frattini generation for `Gal(ℚbar_3 / ℚ_3)` -/

lemma pgroup_exists_zmod3_hom :
    ∀ (c : ℕ), ∀ {P : Type} [Group P] [Finite P],
      Nat.card P = c → IsPGroup 3 P →
      ∀ {H : Subgroup P}, H < ⊤ →
      ∃ φ : P →* Multiplicative (ZMod 3), (∃ x : P, φ x ≠ 1) ∧ ∀ h ∈ H, φ h = 1 := by
  intro c
  refine Nat.strongRecOn (motive := fun c =>
    ∀ {P : Type} [Group P] [Finite P],
      Nat.card P = c → IsPGroup 3 P →
      ∀ {H : Subgroup P}, H < ⊤ →
      ∃ φ : P →* Multiplicative (ZMod 3), (∃ x : P, φ x ≠ 1) ∧ ∀ h ∈ H, φ h = 1)
    c fun c ih {P} _ _ hcard hP {H} hH => ?_
  have hnt : Nontrivial P := by
    obtain ⟨x, hx⟩ : ∃ x : P, x ∉ H := by
      by_contra hall; push Not at hall
      exact hH.ne (eq_top_iff.mpr fun x _ => hall x)
    exact ⟨⟨x, 1, fun h => hx (h ▸ H.one_mem)⟩⟩
  have hZ : ⊥ < Subgroup.center P := hP.bot_lt_center
  have hcard_pos : 0 < c := by rw [← hcard]; exact Nat.card_pos
  by_cases hZH : Subgroup.center P ≤ H
  · let Q := P ⧸ Subgroup.center P
    have hZ_gt : 1 < Nat.card (Subgroup.center P) := by
      obtain ⟨z, hz, hz1⟩ : ∃ z ∈ Subgroup.center P, z ≠ 1 := by
        by_contra hall; push Not at hall
        exact hZ.ne' (eq_bot_iff.mpr fun z hz => Subgroup.mem_bot.mpr (hall z hz))
      have _ : Nontrivial (Subgroup.center P) :=
        ⟨⟨⟨z, hz⟩, 1, fun h => hz1 (congr_arg Subtype.val h)⟩⟩
      exact Finite.one_lt_card
    have hQ_lt : Nat.card Q < c := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center P)
      rw [hcard] at hm
      have hQp : 0 < Nat.card Q := Nat.card_pos
      nlinarith
    let π : P →* Q := QuotientGroup.mk' (Subgroup.center P)
    let HQ : Subgroup Q := H.map π
    have hHQ_lt : HQ < ⊤ := lt_top_iff_ne_top.mpr fun htop => hH.ne (eq_top_iff.mpr fun x _ => by
      have : π x ∈ HQ := htop ▸ Subgroup.mem_top _
      obtain ⟨h, hh, hxh⟩ := this
      have hker : h⁻¹ * x ∈ Subgroup.center P := QuotientGroup.eq.mp hxh
      simpa using H.mul_mem hh (hZH hker))
    obtain ⟨ψ, ⟨y, hy⟩, hψH⟩ :=
      ih (Nat.card Q) hQ_lt rfl (hP.to_quotient (Subgroup.center P)) hHQ_lt
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center P) y
    exact ⟨ψ.comp π, ⟨x, hy⟩, fun h hh => hψH (π h) ⟨h, hh, rfl⟩⟩
  · have hex_z0 : ∃ z ∈ Subgroup.center P, z ∉ H := by
      by_contra hall; push Not at hall; exact hZH hall
    obtain ⟨z0, hz0Z, hz0H⟩ := hex_z0
    obtain ⟨k, hk⟩ := hP z0
    have hex_z : ∃ z ∈ Subgroup.center P, z ∉ H ∧ z ^ 3 ∈ H := by
      have hmem_k : z0 ^ (3 ^ k) ∈ H := by rw [hk]; exact H.one_mem
      clear hk
      induction k with
      | zero => simp at hmem_k; exact absurd hmem_k hz0H
      | succ j ihj =>
        by_cases hj : z0 ^ (3 ^ j) ∈ H
        · exact ihj hj
        · exact ⟨z0 ^ (3 ^ j), (Subgroup.center P).pow_mem hz0Z _, hj,
            by rwa [← pow_mul, ← pow_succ]⟩
    obtain ⟨z, hzZ, hzH, hz3H⟩ := hex_z
    have hz_comm : ∀ x : P, z * x = x * z := fun x => (Subgroup.mem_center_iff.mp hzZ x).symm
    let Z1 : Subgroup P := Subgroup.zpowers z
    have hZ1_norm : Z1.Normal := ⟨fun w hw g => by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      have hgc : ∀ m : ℤ, g * z ^ m * g⁻¹ = z ^ m := fun m => by
        have h1 : g * z * g⁻¹ = z := by rw [← hz_comm g, mul_inv_cancel_right]
        let cf : P →* P := MulAut.conj g
        change cf (z ^ m) = z ^ m
        rw [map_zpow]; change (g * z * g⁻¹) ^ m = z ^ m; rw [h1]
      rw [hgc]; exact Subgroup.zpow_mem_zpowers z m⟩
    let HZ : Subgroup P := H ⊔ Z1
    by_cases hHZ : HZ ≠ ⊤
    · have hz1 : z ≠ 1 := fun h => hzH (h ▸ H.one_mem)
      have hZ1_gt : 1 < Nat.card Z1 := by
        have _ : Nontrivial Z1 :=
          ⟨⟨⟨z, Subgroup.mem_zpowers z⟩, 1, fun h => hz1 (congr_arg Subtype.val h)⟩⟩
        exact Finite.one_lt_card
      let Q := P ⧸ Z1
      have hQ_lt : Nat.card Q < c := by
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup Z1
        rw [hcard] at hm
        have hQp : 0 < Nat.card Q := Nat.card_pos
        nlinarith
      let π : P →* Q := QuotientGroup.mk' Z1
      have hltQ : HZ.map π < ⊤ := lt_top_iff_ne_top.mpr fun htop =>
        hHZ (eq_top_iff.mpr fun x _ => by
          have : π x ∈ HZ.map π := htop ▸ Subgroup.mem_top _
          obtain ⟨u, hu, hux⟩ := this
          have hker : u⁻¹ * x ∈ Z1 := QuotientGroup.eq.mp hux
          have hZ1_le : Z1 ≤ HZ := le_sup_right
          simpa using HZ.mul_mem hu (hZ1_le hker))
      have hH_le : H ≤ HZ := le_sup_left
      obtain ⟨ψ, ⟨y, hy⟩, hψH⟩ := ih (Nat.card Q) hQ_lt rfl (hP.to_quotient Z1) hltQ
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z1 y
      exact ⟨ψ.comp π, ⟨x, hy⟩, fun h hh => hψH (π h) ⟨h, hH_le hh, rfl⟩⟩
    · have htop : HZ = ⊤ := not_not.mp hHZ
      have hzpow_mod : ∀ m : ℤ, ∃ r : ℕ, r < 3 ∧ z ^ m * (z ^ r)⁻¹ ∈ H := fun m => by
        set r : ℕ := (m % 3).toNat
        have hr0 : 0 ≤ m % 3 := Int.emod_nonneg m (by omega)
        have hr3 : m % 3 < 3 := Int.emod_lt_of_pos m (by omega)
        obtain ⟨q, hq⟩ : (3 : ℤ) ∣ m - (r : ℤ) := by omega
        refine ⟨r, by omega, ?_⟩
        have heq : z ^ m * (z ^ r)⁻¹ = (z ^ 3) ^ q := by
          have h3eq : (3 : ℤ) = ((3 : ℕ) : ℤ) := rfl
          rw [← zpow_natCast z r, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg, hq,
            zpow_mul, h3eq, zpow_natCast]
        rw [heq]; exact H.zpow_mem hz3H q
      have hrep : ∀ x : P, ∃ r : ℕ, r < 3 ∧ x * (z ^ r)⁻¹ ∈ H := fun x => by
        have hzc_z : ∀ (m : ℤ) (u : P), z ^ m * u = u * z ^ m := fun m u =>
          (Subgroup.mem_center_iff.mp ((Subgroup.center P).zpow_mem hzZ m) u).symm
        let Ksub : Subgroup P := {
          carrier := {u | ∃ h ∈ H, ∃ m : ℤ, h * z ^ m = u}
          one_mem' := ⟨1, H.one_mem, 0, by simp⟩
          mul_mem' := fun ⟨h₁, hh₁, m₁, ha⟩ ⟨h₂, hh₂, m₂, hb⟩ =>
            ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, m₁ + m₂, by
              rw [← ha, ← hb, zpow_add, mul_assoc h₁ h₂, ← mul_assoc h₂ (z ^ m₁),
                ← hzc_z m₁ h₂]; group⟩
          inv_mem' := fun ⟨h, hh, m, ha⟩ =>
            ⟨h⁻¹, H.inv_mem hh, -m, by
              rw [← ha, mul_inv_rev, ← zpow_neg, hzc_z (-m) h⁻¹]⟩ }
        have hle : HZ ≤ Ksub := sup_le
          (fun h hh => ⟨h, hh, 0, by simp⟩)
          (fun w hw => by
            obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
            exact ⟨1, H.one_mem, m, one_mul _⟩)
        obtain ⟨h, hh, m, rfl⟩ := hle (htop ▸ Subgroup.mem_top x)
        obtain ⟨r, hr, hzr⟩ := hzpow_mod m
        exact ⟨r, hr, by rw [mul_assoc]; exact H.mul_mem hh hzr⟩
      have hunique : ∀ {r₁ r₂ : ℕ}, r₁ < 3 → r₂ < 3 → z ^ r₁ * (z ^ r₂)⁻¹ ∈ H → r₁ = r₂ := by
        intro r₁ r₂ hr₁ hr₂ hmem
        by_contra hne
        rcases (show (r₁ = 0 ∧ r₂ = 1) ∨ (r₁ = 0 ∧ r₂ = 2) ∨ (r₁ = 1 ∧ r₂ = 0) ∨
            (r₁ = 1 ∧ r₂ = 2) ∨ (r₁ = 2 ∧ r₂ = 0) ∨ (r₁ = 2 ∧ r₂ = 1) by omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hzH (by simpa using H.inv_mem hmem)
        · rw [pow_zero, one_mul] at hmem
          have h1 : z ^ 3 * (z ^ 2)⁻¹ ∈ H := H.mul_mem hz3H hmem
          have h2 : z ^ 3 * (z ^ 2)⁻¹ = z := by
            rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, mul_inv_cancel_right, pow_one]
          rw [h2] at h1; exact hzH h1
        · exact hzH (by simpa using hmem)
        · have h2 : z ^ 1 * (z ^ 2)⁻¹ = z⁻¹ := by
            rw [pow_one, show (2 : ℕ) = 1 + 1 by rfl, pow_add, pow_one, mul_inv_rev,
              mul_inv_cancel_left]
          rw [h2] at hmem; exact hzH (by simpa using H.inv_mem hmem)
        · rw [pow_zero, inv_one, mul_one] at hmem
          have h1 : z ^ 3 * (z ^ 2)⁻¹ ∈ H := H.mul_mem hz3H (H.inv_mem hmem)
          have h2 : z ^ 3 * (z ^ 2)⁻¹ = z := by
            rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, mul_inv_cancel_right, pow_one]
          rw [h2] at h1; exact hzH h1
        · have h2 : z ^ 2 * (z ^ 1)⁻¹ = z := by
            rw [show (2 : ℕ) = 1 + 1 by rfl, pow_add, mul_inv_cancel_right, pow_one]
          rw [h2] at hmem; exact hzH hmem
      choose rf hrf_lt hrf_mem using hrep
      have hzc_inv : ∀ (k : ℕ) (u : P), (z ^ k)⁻¹ * u = u * (z ^ k)⁻¹ := fun k u => by
        have hc : z ^ k * u = u * z ^ k := by
          induction k with
          | zero => simp
          | succ k ihk => rw [pow_succ', mul_assoc, ihk, ← mul_assoc, hz_comm, mul_assoc]
        apply mul_left_cancel (a := z ^ k)
        rw [mul_inv_cancel_left, ← mul_assoc, hc, mul_inv_cancel_right]
      let φ : P →* Multiplicative (ZMod 3) := {
        toFun := fun x => Multiplicative.ofAdd ((rf x : ℕ) : ZMod 3)
        map_one' := by
          have h0 : 0 = rf 1 :=
            hunique (r₁ := 0) (by omega) (hrf_lt 1) (by rw [pow_zero]; exact hrf_mem 1)
          rw [← h0, Nat.cast_zero, ofAdd_zero]
        map_mul' := fun x y => by
          rw [← ofAdd_add, ← Nat.cast_add]
          congr 1
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hrf_lt (x * y))]
          set s := (rf x + rf y) % 3
          have hs_lt : s < 3 := Nat.mod_lt _ (by omega)
          refine hunique (hrf_lt (x * y)) hs_lt ?_
          have hxy : (x * y) * (z ^ (rf x + rf y))⁻¹ ∈ H := by
            have hp : (x * (z ^ rf x)⁻¹) * (y * (z ^ rf y)⁻¹) =
                (x * y) * (z ^ (rf x + rf y))⁻¹ := by
              rw [pow_add, mul_inv_rev, mul_assoc x, ← mul_assoc (z ^ rf x)⁻¹,
                hzc_inv (rf x) y]
              group
            rw [← hp]; exact H.mul_mem (hrf_mem x) (hrf_mem y)
          have hmod_z : z ^ (rf x + rf y) * (z ^ s)⁻¹ ∈ H := by
            have hd : z ^ (rf x + rf y) = (z ^ 3) ^ ((rf x + rf y) / 3) * z ^ s := by
              rw [← pow_mul, ← pow_add, add_comm (3 * _), Nat.mod_add_div]
            rw [hd, mul_inv_cancel_right]
            exact H.pow_mem hz3H _
          have hinv1 := H.inv_mem (hrf_mem (x * y))
          have hprod := H.mul_mem (H.mul_mem hinv1 hxy) hmod_z
          simpa [mul_assoc] using hprod }
      refine ⟨φ, ⟨z, ?_⟩, fun h hh => ?_⟩
      · have hrz : rf z = 1 := hunique (r₂ := 1) (hrf_lt z) (by omega) (by
          rw [pow_one]
          have h1 := H.inv_mem (hrf_mem z)
          rwa [mul_inv_rev, inv_inv] at h1)
        change Multiplicative.ofAdd ((rf z : ℕ) : ZMod 3) ≠ 1
        rw [hrz, Nat.cast_one]
        intro h1
        exact one_ne_zero (Multiplicative.ofAdd.injective h1)
      · have hrh : 0 = rf h := hunique (r₁ := 0) (by omega) (hrf_lt h) (by
          rw [pow_zero, one_mul]
          have h1 := H.mul_mem (H.inv_mem hh) (hrf_mem h)
          rwa [← mul_assoc, inv_mul_cancel, one_mul] at h1)
        change Multiplicative.ofAdd ((rf h : ℕ) : ZMod 3) = 1
        rw [← hrh, Nat.cast_zero, ofAdd_zero]

noncomputable def frattiniG3 : Subgroup G3 := ⨅ ψ : ContZ3Char ⊥, contZ3Ker ψ

instance frattiniG3_normal : frattiniG3.Normal :=
  ⟨fun h hh g => Subgroup.mem_iInf.mpr fun ψ =>
    contZ3Ker_conj ψ g h (Subgroup.mem_iInf.mp hh ψ)⟩

instance finite_quot_frattiniG3 : Finite (G3 ⧸ frattiniG3) := by
  have _ : Finite (ContZ3Char ⊥) := finite_contZ3Char_bot
  let evalCoset : G3 ⧸ frattiniG3 → (ContZ3Char ⊥ → ZMod 3) :=
    Quotient.lift (fun g ψ => ψ.toFun g) fun g₁ g₂ hrel => by
      funext ψ
      have hmem : g₁⁻¹ * g₂ ∈ frattiniG3 := QuotientGroup.leftRel_apply.mp hrel
      have h0 : ψ.toFun (g₁⁻¹ * g₂) = 0 := Subgroup.mem_iInf.mp hmem ψ
      rw [ψ.map_mul, contZ3Char_inv, neg_add_eq_zero] at h0
      exact h0
  refine Finite.of_injective evalCoset fun q₁ q₂ heq => ?_
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  refine QuotientGroup.eq.mpr (Subgroup.mem_iInf.mpr fun ψ => ?_)
  change ψ.toFun (g₁⁻¹ * g₂) = 0
  have hψ : ψ.toFun g₁ = ψ.toFun g₂ := congr_fun heq ψ
  rw [ψ.map_mul, contZ3Char_inv, hψ, neg_add_cancel]

noncomputable def numGens : ℕ :=
  let _ : Fintype (G3 ⧸ frattiniG3) := Fintype.ofFinite (G3 ⧸ frattiniG3)
  Fintype.card (G3 ⧸ frattiniG3)

noncomputable def frattiniGen : Fin numGens → G3 :=
  let _ : Fintype (G3 ⧸ frattiniG3) := Fintype.ofFinite (G3 ⧸ frattiniG3)
  let e : Fin numGens ≃ (G3 ⧸ frattiniG3) := (Fintype.equivFin (G3 ⧸ frattiniG3)).symm
  fun k => Classical.choose (QuotientGroup.mk_surjective (e k))

lemma frattiniGen_covers (g : G3) :
    ∃ k : Fin numGens, (frattiniGen k)⁻¹ * g ∈ frattiniG3 := by
  let _ : Fintype (G3 ⧸ frattiniG3) := Fintype.ofFinite (G3 ⧸ frattiniG3)
  let e : Fin numGens ≃ (G3 ⧸ frattiniG3) := (Fintype.equivFin (G3 ⧸ frattiniG3)).symm
  refine ⟨e.symm (QuotientGroup.mk g), QuotientGroup.eq.mp ?_⟩
  have hs : QuotientGroup.mk (frattiniGen (e.symm (QuotientGroup.mk g))) =
      e (e.symm (QuotientGroup.mk g)) :=
    Classical.choose_spec (QuotientGroup.mk_surjective (e (e.symm (QuotientGroup.mk g))))
  rw [hs, e.apply_symm_apply]

lemma frattini_submonoid_generates {P : Type} [Group P] [Finite P]
    (hP : IsPGroup 3 P) (f : G3 →* P) (hf : IsOpen {g : G3 | f g = 1}) (g : G3) :
    f g ∈ Submonoid.closure (Set.range fun k : Fin numGens => f (frattiniGen k)) := by
  let Q : Subgroup P := f.range
  have hPQ : IsPGroup 3 Q := hP.to_subgroup Q
  let fQ : G3 →* Q := f.rangeRestrict
  let H : Subgroup Q := Subgroup.closure (Set.range fun k : Fin numGens => fQ (frattiniGen k))
  have hH_top : H = ⊤ := by
    by_contra hne
    obtain ⟨φ, ⟨y, hy⟩, hφH⟩ := pgroup_exists_zmod3_hom (Nat.card Q) rfl hPQ
      (lt_top_iff_ne_top.mpr hne)
    let ψ : ContZ3Char ⊥ := {
      toFun := fun x => Multiplicative.toAdd (φ (fQ x))
      map_one := by rw [map_one, map_one, toAdd_one]
      map_mul := fun a b => by rw [map_mul, map_mul, toAdd_mul]
      isOpen_ker := by
        let K : Subgroup G3 := {
          carrier := {x | Multiplicative.toAdd (φ (fQ x)) = 0}
          one_mem' := by change Multiplicative.toAdd (φ (fQ 1)) = 0; simp
          mul_mem' := fun {a b} ha hb => by
            change Multiplicative.toAdd (φ (fQ (a * b))) = 0
            rw [map_mul, map_mul, toAdd_mul]
            exact add_eq_zero_iff_eq_neg.mpr (by rw [ha, hb, neg_zero])
          inv_mem' := fun {a} ha => by
            change Multiplicative.toAdd (φ (fQ a⁻¹)) = 0
            rw [map_inv, map_inv, toAdd_inv]; exact neg_eq_zero.mpr ha }
        refine isOpen_of_one_nhds_sub K
          (Filter.mem_of_superset (hf.mem_nhds f.map_one) fun x hx => ?_)
        change Multiplicative.toAdd (φ (fQ x)) = 0
        have hx1 : fQ x = 1 := Subtype.ext hx
        rw [hx1, map_one, toAdd_one] }
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective y
    obtain ⟨k, hk⟩ := frattiniGen_covers x
    have hk0 : ψ.toFun ((frattiniGen k)⁻¹ * x) = 0 := Subgroup.mem_iInf.mp hk ψ
    have hgk0 : ψ.toFun (frattiniGen k) = 0 := by
      change Multiplicative.toAdd (φ (fQ (frattiniGen k))) = 0
      rw [hφH _ (Subgroup.subset_closure ⟨k, rfl⟩), toAdd_one]
    have hx0 : ψ.toFun x = 0 := by
      have : x = frattiniGen k * ((frattiniGen k)⁻¹ * x) := by group
      rw [this, ψ.map_mul, hgk0, hk0, add_zero]
    exact hy (Multiplicative.toAdd.injective hx0)
  let M : Submonoid P := Submonoid.closure (Set.range fun k : Fin numGens => f (frattiniGen k))
  have hinv_closed : ∀ u ∈ M, u⁻¹ ∈ M := fun u hu => by
    obtain ⟨r, hr⟩ := hP u
    have hpow : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
    have heq : u⁻¹ = u ^ (3 ^ r - 1) := by
      apply mul_left_cancel (a := u)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hpow, hr]
    rw [heq]; exact M.pow_mem hu _
  let MS : Subgroup Q := {
    carrier := {q | q.1 ∈ M}
    one_mem' := M.one_mem
    mul_mem' := fun ha hb => M.mul_mem ha hb
    inv_mem' := fun ha => hinv_closed _ ha }
  have hle : H ≤ MS := (Subgroup.closure_le MS).mpr fun q hq => by
    obtain ⟨k, rfl⟩ := hq
    exact Submonoid.subset_closure ⟨k, rfl⟩
  exact hle (hH_top ▸ Subgroup.mem_top (fQ g))

/-! ### Part 4C: Universal framed deformation ring `(univRsq, univRhosq)` of trivial `ρbar` -/

abbrev GenIdx : Type := Fin numGens × Fin 2 × Fin 2

abbrev Sring : Type := MvPowerSeries GenIdx ℤ_[3]

noncomputable abbrev sCoeff (d : GenIdx →₀ ℕ) (F : Sring) : ℤ_[3] :=
  MvPowerSeries.coeff (R := ℤ_[3]) d F

noncomputable def mvDeg (d : GenIdx →₀ ℕ) : ℕ := ∑ idx : GenIdx, d idx

lemma mvDeg_zero : mvDeg 0 = 0 := by simp [mvDeg]

lemma mvDeg_add (d₁ d₂ : GenIdx →₀ ℕ) : mvDeg (d₁ + d₂) = mvDeg d₁ + mvDeg d₂ := by
  simp only [mvDeg, Finsupp.add_apply, Finset.sum_add_distrib]

lemma mvDeg_eq_zero_iff {d : GenIdx →₀ ℕ} : mvDeg d = 0 ↔ d = 0 := by
  simp only [mvDeg, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, Finsupp.ext_iff,
    Finsupp.zero_apply]

lemma mvDeg_single (idx : GenIdx) (k : ℕ) : mvDeg (Finsupp.single idx k) = k := by
  simp [mvDeg]

noncomputable def mvLowFinset (N : ℕ) : Finset (GenIdx →₀ ℕ) :=
  ((Fintype.piFinset fun _ : GenIdx => Finset.range N).map
    ⟨fun f => Finsupp.equivFunOnFinite.symm f,
      Finsupp.equivFunOnFinite.symm.injective⟩).filter fun d => mvDeg d < N

lemma mem_mvLowFinset {N : ℕ} {d : GenIdx →₀ ℕ} :
    d ∈ mvLowFinset N ↔ mvDeg d < N := by
  simp only [mvLowFinset, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
    Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨⟨fun idx => d idx, fun idx => ?_, ?_⟩, h⟩⟩
  · have hle : d idx ≤ mvDeg d :=
      Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
    exact lt_of_le_of_lt hle h
  · ext idx; rfl

lemma sring_mem_max (F : Sring) :
    F ∈ IsLocalRing.maximalIdeal Sring ↔
      (3 : ℤ_[3]) ∣ (MvPowerSeries.constantCoeff (σ := GenIdx) (R := ℤ_[3])) F := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  rfl

lemma sring_C_three_mem_max :
    (MvPowerSeries.C (3 : ℤ_[3]) : Sring) ∈ IsLocalRing.maximalIdeal Sring := by
  rw [sring_mem_max, MvPowerSeries.constantCoeff_C]

lemma sring_X_mem_max (idx : GenIdx) :
    (MvPowerSeries.X idx : Sring) ∈ IsLocalRing.maximalIdeal Sring := by
  rw [sring_mem_max, MvPowerSeries.constantCoeff_X]; exact dvd_zero 3

noncomputable def sMonom (d : GenIdx →₀ ℕ) : Sring :=
  ∏ idx : GenIdx, (MvPowerSeries.X idx : Sring) ^ d idx

lemma sMonom_eq_monomial (d : GenIdx →₀ ℕ) :
    sMonom d = MvPowerSeries.monomial d (1 : ℤ_[3]) := by
  have haux : ∀ (T : Finset GenIdx),
      (∏ idx ∈ T, (MvPowerSeries.X idx : Sring) ^ d idx) =
        MvPowerSeries.monomial (∑ idx ∈ T, Finsupp.single idx (d idx)) (1 : ℤ_[3]) := by
    intro T
    refine Finset.induction_on T (by simp [MvPowerSeries.monomial_zero_eq_C_apply])
      fun a T haT ih => ?_
    have hpow : ∀ k : ℕ, (MvPowerSeries.X a : Sring) ^ k =
        MvPowerSeries.monomial (Finsupp.single a k) (1 : ℤ_[3]) := fun k => by
      induction k with
      | zero => simp [MvPowerSeries.monomial_zero_eq_C_apply]
      | succ k ihk =>
        rw [pow_succ, ihk, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one,
          Finsupp.single_add]
    rw [Finset.prod_insert haT, Finset.sum_insert haT, hpow, ih,
      MvPowerSeries.monomial_mul_monomial, mul_one]
  have hsum : (∑ idx : GenIdx, Finsupp.single idx (d idx)) = d := by
    ext j; simp
  simpa only [sMonom, hsum] using haux Finset.univ

lemma sMonom_mem_max_pow (d : GenIdx →₀ ℕ) :
    sMonom d ∈ IsLocalRing.maximalIdeal Sring ^ mvDeg d := by
  unfold sMonom mvDeg
  have haux : ∀ T : Finset GenIdx,
      (∏ idx ∈ T, (MvPowerSeries.X idx : Sring) ^ d idx) ∈
        IsLocalRing.maximalIdeal Sring ^ (∑ idx ∈ T, d idx) := by
    intro T
    refine Finset.induction_on T (by simp) fun a T haT ih => ?_
    rw [Finset.prod_insert haT, Finset.sum_insert haT, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (sring_X_mem_max a) (d a)) ih
  exact haux Finset.univ

lemma sring_tail_mem_max_pow :
    ∀ (N : ℕ) (F : Sring), (∀ d : GenIdx →₀ ℕ, mvDeg d < N → sCoeff d F = 0) →
      F ∈ IsLocalRing.maximalIdeal Sring ^ N
  | 0, _, _ => by simp
  | N + 1, F, hF => by
    let l : List GenIdx := Finset.univ.toList
    have hl_mem : ∀ idx : GenIdx, idx ∈ l := fun idx => Finset.mem_toList.mpr (Finset.mem_univ idx)
    let firstPos : (GenIdx →₀ ℕ) → Option GenIdx := fun d => l.find? fun idx => d idx != 0
    let part : GenIdx → Sring := fun idx d =>
      if firstPos (d + Finsupp.single idx 1) = some idx then
        sCoeff (d + Finsupp.single idx 1) F
      else 0
    have hdecomp : F = ∑ idx : GenIdx, (MvPowerSeries.X idx : Sring) * part idx := by
      refine MvPowerSeries.ext fun d => ?_
      change sCoeff d F = (MvPowerSeries.coeff (R := ℤ_[3]) d)
        (∑ idx : GenIdx, (MvPowerSeries.X idx : Sring) * part idx)
      rw [map_sum]
      by_cases hd0 : d = 0
      · subst hd0
        rw [hF 0 (by rw [mvDeg_zero]; omega)]
        symm
        refine Finset.sum_eq_zero fun idx _ => ?_
        rw [mul_comm, MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial,
          if_neg (fun hle => by have := hle idx; simp at this)]
      · have hex : ∃ idx ∈ l, (d idx != 0) = true := by
          have : ∃ idx : GenIdx, d idx ≠ 0 := by
            by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
          obtain ⟨idx, hidx⟩ := this
          exact ⟨idx, hl_mem idx, bne_iff_ne.mpr hidx⟩
        have hisSome : (l.find? fun idx => d idx != 0).isSome = true := by
          cases hf : l.find? (fun idx => d idx != 0) with
          | none =>
            obtain ⟨i, hi, hdi⟩ := hex
            exact absurd hdi (by simpa using List.find?_eq_none.mp hf i hi)
          | some _ => rfl
        obtain ⟨idx₀, hfind⟩ := Option.isSome_iff_exists.mp hisSome
        have hfind_p : (d idx₀ != 0) = true :=
          List.find?_some (p := fun idx => d idx != 0) hfind
        have hpos₀ : 0 < d idx₀ :=
          Nat.pos_of_ne_zero (bne_iff_ne.mp hfind_p)
        have hle₀ : Finsupp.single idx₀ 1 ≤ d := fun j => by
          by_cases hj : j = idx₀
          · subst hj; rw [Finsupp.single_eq_same]; exact hpos₀
          · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
        have hsub_add : d - Finsupp.single idx₀ 1 + Finsupp.single idx₀ 1 = d :=
          tsub_add_cancel_of_le hle₀
        rw [Finset.sum_eq_single idx₀]
        · rw [mul_comm, MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial, if_pos hle₀, mul_one]
          change sCoeff d F = part idx₀ (d - Finsupp.single idx₀ 1)
          have hfp0 : firstPos d = some idx₀ := hfind
          simp only [part, hsub_add, hfp0, ↓reduceIte]
        · intro idx _ hne
          rw [mul_comm, MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial]
          by_cases hle : Finsupp.single idx 1 ≤ d
          · rw [if_pos hle, mul_one]
            change part idx (d - Finsupp.single idx 1) = 0
            have hsa : d - Finsupp.single idx 1 + Finsupp.single idx 1 = d :=
              tsub_add_cancel_of_le hle
            have hne_some : firstPos d ≠ some idx := by
              rw [show firstPos d = some idx₀ from hfind]
              exact fun h => hne (Option.some.inj h).symm
            simp only [part, hsa, if_neg hne_some]
          · rw [if_neg hle]
        · intro h; exact absurd (Finset.mem_univ idx₀) h
    rw [hdecomp, pow_succ']
    refine Ideal.sum_mem _ fun idx _ => Ideal.mul_mem_mul (sring_X_mem_max idx) ?_
    refine sring_tail_mem_max_pow N (part idx) fun d hd => ?_
    change part idx d = 0
    have hdeg1 : mvDeg (d + Finsupp.single idx 1) < N + 1 := by
      rw [mvDeg_add, mvDeg_single]; omega
    simp only [part, hF _ hdeg1, ite_self]

noncomputable def sTrunc (N : ℕ) (F : Sring) : Sring :=
  ∑ d ∈ mvLowFinset N, MvPowerSeries.C (sCoeff d F) * sMonom d

lemma sCoeff_sTrunc (N : ℕ) (F : Sring) (d : GenIdx →₀ ℕ) :
    sCoeff d (sTrunc N F) = if mvDeg d < N then sCoeff d F else 0 := by
  classical
  change (MvPowerSeries.coeff (R := ℤ_[3]) d)
    (∑ b ∈ mvLowFinset N, MvPowerSeries.C (sCoeff b F) * sMonom b) = _
  rw [map_sum]
  have hterm : ∀ b : GenIdx →₀ ℕ,
      (MvPowerSeries.coeff (R := ℤ_[3]) d) (MvPowerSeries.C (sCoeff b F) * sMonom b) =
        if d = b then sCoeff b F else 0 := fun b => by
    rw [mul_comm, MvPowerSeries.coeff_mul_C, sMonom_eq_monomial, MvPowerSeries.coeff_monomial]
    by_cases hdb : d = b
    · rw [if_pos hdb, if_pos hdb, one_mul]
    · rw [if_neg hdb, if_neg hdb, zero_mul]
  rw [Finset.sum_congr rfl fun b _ => hterm b]
  by_cases hd : mvDeg d < N
  · rw [if_pos hd, Finset.sum_eq_single d]
    · exact if_pos rfl
    · intro b _ hbd; exact if_neg (Ne.symm hbd)
    · intro hnot; exact absurd (mem_mvLowFinset.mpr hd) hnot
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun b hb => if_neg fun hdb => hd ?_
    rw [hdb]; exact mem_mvLowFinset.mp hb

lemma sub_sTrunc_mem_max_pow (N : ℕ) (F : Sring) :
    F - sTrunc N F ∈ IsLocalRing.maximalIdeal Sring ^ N :=
  sring_tail_mem_max_pow N (F - sTrunc N F) fun d hd => by
    rw [sCoeff, map_sub, show (MvPowerSeries.coeff d) (sTrunc N F) = sCoeff d (sTrunc N F) from rfl,
      sCoeff_sTrunc, if_pos hd, sub_self]

lemma sring_mem_max_pow_of_coeff {F : Sring} {N : ℕ}
    (h : ∀ d : GenIdx →₀ ℕ, mvDeg d < N → (3 : ℤ_[3]) ^ (N - mvDeg d) ∣ sCoeff d F) :
    F ∈ IsLocalRing.maximalIdeal Sring ^ N := by
  have hsp : F = sTrunc N F + (F - sTrunc N F) := by ring
  rw [hsp]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun d hd => ?_) (sub_sTrunc_mem_max_pow N F)
  have hlt : mvDeg d < N := mem_mvLowFinset.mp hd
  obtain ⟨q, hq⟩ := h d hlt
  have hfac : MvPowerSeries.C (sCoeff d F) * sMonom d =
      MvPowerSeries.C q * ((MvPowerSeries.C (3 : ℤ_[3]) : Sring) ^ (N - mvDeg d) * sMonom d) := by
    rw [hq, map_mul, map_pow]; ring
  rw [hfac]
  have hcm : (MvPowerSeries.C (3 : ℤ_[3]) : Sring) ^ (N - mvDeg d) * sMonom d ∈
      IsLocalRing.maximalIdeal Sring ^ N := by
    set k := N - mvDeg d
    have hNk : N = k + mvDeg d := by omega
    rw [hNk, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow sring_C_three_mem_max k)
      (sMonom_mem_max_pow d)
  exact Ideal.mul_mem_left _ _ hcm

lemma sring_dvd_coeff_of_mem_max_pow :
    ∀ {N : ℕ} {F : Sring}, F ∈ IsLocalRing.maximalIdeal Sring ^ N →
      ∀ {d : GenIdx →₀ ℕ}, mvDeg d < N → (3 : ℤ_[3]) ^ (N - mvDeg d) ∣ sCoeff d F
  | 0, _, _, _, hd => absurd hd (Nat.not_lt_zero _)
  | N + 1, F, hF, d, hd => by
    classical
    rw [pow_succ] at hF
    refine Submodule.mul_induction_on hF (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [sCoeff, MvPowerSeries.coeff_mul]
      refine Finset.dvd_sum fun p hp => ?_
      have hpeq : mvDeg p.1 + mvDeg p.2 = mvDeg d := by
        rw [← mvDeg_add, Finset.mem_antidiagonal.mp hp]
      by_cases hp2 : p.2 = 0
      · have hp2d : mvDeg p.2 = 0 := by rw [hp2, mvDeg_zero]
        have hb3 : (3 : ℤ_[3]) ∣ sCoeff 0 b := by
          rw [sCoeff, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
          exact (sring_mem_max b).mp hb
        rw [hp2]
        by_cases hp1N : mvDeg p.1 < N
        · have ha3 := sring_dvd_coeff_of_mem_max_pow ha hp1N
          rw [show N + 1 - mvDeg d = (N - mvDeg p.1) + 1 by omega, pow_succ]
          exact mul_dvd_mul ha3 hb3
        · rw [show N + 1 - mvDeg d = 1 by omega, pow_one]
          exact dvd_mul_of_dvd_right hb3 _
      · have hp2_pos : 0 < mvDeg p.2 :=
          Nat.pos_of_ne_zero fun h0 => hp2 (mvDeg_eq_zero_iff.mp h0)
        have ha3 := sring_dvd_coeff_of_mem_max_pow ha (show mvDeg p.1 < N by omega)
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (by omega)) ha3) _
    · rw [sCoeff, map_add]; exact dvd_add hx hy

instance isAdicComplete_sring :
    IsAdicComplete (IsLocalRing.maximalIdeal Sring) Sring where
  prec' f hf := by
    have hsub : ∀ {m n : ℕ}, m ≤ n →
        f m - f n ∈ IsLocalRing.maximalIdeal Sring ^ m := fun {m n} hmn => by
      have hs := hf hmn
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hs
    have hcd : ∀ (d : GenIdx →₀ ℕ) (m n : ℕ), m ≤ n →
        (3 : ℤ_[3]) ^ m ∣ sCoeff d (f (mvDeg d + m)) - sCoeff d (f (mvDeg d + n)) := by
      intro d m n hmn
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hd := sring_dvd_coeff_of_mem_max_pow
          (hsub (show mvDeg d + m ≤ mvDeg d + n by omega)) (d := d) (by omega)
        rwa [Nat.add_sub_cancel_left, sCoeff, map_sub] at hd
    have hcau : ∀ d : GenIdx →₀ ℕ, CauchySeq (fun m : ℕ => sCoeff d (f (mvDeg d + m))) :=
      fun d => Metric.cauchySeq_iff.mpr fun ε hε => by
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 : ℝ)⁻¹ < 1)
        refine ⟨M, fun m hm n hn => ?_⟩
        rw [dist_eq_norm]
        have hd : (3 : ℤ_[3]) ^ M ∣
            sCoeff d (f (mvDeg d + m)) - sCoeff d (f (mvDeg d + n)) := by
          rcases le_total m n with hle | hle
          · exact dvd_trans (pow_dvd_pow 3 hm) (hcd d m n hle)
          · rw [← dvd_neg, neg_sub]; exact dvd_trans (pow_dvd_pow 3 hn) (hcd d n m hle)
        exact (padicInt_dvd_three_pow_iff_norm.mp hd).trans_lt (by rwa [← inv_three_pow_eq_zpow])
    choose c hc using fun d => cauchySeq_tendsto_of_complete (hcau d)
    let L : Sring := c
    refine ⟨L, fun M => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hsp : f M - L = (f M - f (2 * M)) + (f (2 * M) - L) := by ring
    rw [hsp]
    refine Ideal.add_mem _ (hsub (by omega)) (sring_mem_max_pow_of_coeff fun d hd => ?_)
    rw [sCoeff, map_sub, padicInt_dvd_three_pow_iff_norm]
    have htend : Filter.Tendsto
        (fun n : ℕ => ‖sCoeff d (f (2 * M)) - sCoeff d (f (mvDeg d + n))‖)
        Filter.atTop (nhds ‖sCoeff d (f (2 * M)) - c d‖) :=
      (continuous_norm.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp (hc d)
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨2 * M - mvDeg d, fun n hn => ?_⟩)
    refine padicInt_dvd_three_pow_iff_norm.mp ?_
    have hdvd := hcd d (2 * M - mvDeg d) n hn
    rw [show mvDeg d + (2 * M - mvDeg d) = 2 * M by omega] at hdvd
    exact dvd_trans (pow_dvd_pow 3 (by omega)) hdvd

lemma adic_mem_eq_zero {A : Type} [CommRing A] (I : Ideal A) [hH : IsHausdorff I A]
    {x : A} (h : ∀ n : ℕ, x ∈ I ^ n) : x = 0 :=
  hH.haus x fun n => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact h n

lemma adic_cauchy_limit {A : Type} [CommRing A] {I : Ideal A} [hC : IsAdicComplete I A]
    (f : ℕ → A) (hf : ∀ {m n : ℕ}, m ≤ n → f m - f n ∈ I ^ m) :
    ∃ y : A, ∀ m : ℕ, f m - y ∈ I ^ m := by
  obtain ⟨y, hy⟩ := hC.toIsPrecomplete.prec (f := f) fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact hf hmn
  refine ⟨y, fun m => ?_⟩
  have hm := hy m
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hm

lemma isLocalHom_map_max {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (φ : R →+* S) (hφ : IsLocalHom φ)
    {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R) :
    φ x ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
  exact fun hu => hx (hφ.map_nonunit x hu)

lemma quot_mem_map_iff {R : Type*} [CommRing R] (K I : Ideal R) (q : R ⧸ K) :
    q ∈ I.map (Ideal.Quotient.mk K) ↔ ∃ m ∈ I, Ideal.Quotient.mk K m = q :=
  Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective

lemma map_one_mat_apply {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i j : Fin 2) :
    φ ((1 : Matrix (Fin 2) (Fin 2) R) i j) = (1 : Matrix (Fin 2) (Fin 2) S) i j := by
  by_cases hij : i = j
  · subst hij; simp only [Matrix.one_apply_eq, map_one]
  · simp only [Matrix.one_apply_ne hij, map_zero]

lemma ideal_pow_mono {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (n : ℕ) :
    I ^ n ≤ J ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h

noncomputable def coeffAlgZ3 (A : CoeffAlg 3 (ZMod 3)) : ℤ_[3] →+* A.Carrier :=
  A.str.comp (WittVector.equiv 3).symm.toRingHom

lemma coeffAlg_three_mem_max (A : CoeffAlg 3 (ZMod 3)) :
    (3 : A.Carrier) ∈ IsLocalRing.maximalIdeal A.Carrier := by
  rw [← A.ker_res, RingHom.mem_ker, map_ofNat]
  exact CharP.cast_eq_zero (ZMod 3) 3

lemma coeffAlg_res_z3 (A : CoeffAlg 3 (ZMod 3)) (c : ℤ_[3]) :
    A.res (coeffAlgZ3 A c) = PadicInt.toZMod c := by
  change (A.res.comp (coeffAlgZ3 A)) c = (PadicInt.toZMod (p := 3)) c
  exact congr_arg (fun φ : ℤ_[3] →+* ZMod 3 => φ c) (local_ringHom_zmod3_unique _ _)

lemma coeffAlgZ3_isLocal (A : CoeffAlg 3 (ZMod 3)) : IsLocalHom (coeffAlgZ3 A) :=
  ⟨fun c hc => by
    have h1 := A.str_isLocal.map_nonunit _ hc
    obtain ⟨u, hu⟩ := h1
    exact ⟨⟨(WittVector.equiv 3) u.1, (WittVector.equiv 3) (↑u⁻¹ : WittVector 3 (ZMod 3)),
      by rw [← map_mul, u.mul_inv, map_one],
      by rw [← map_mul, u.inv_mul, map_one]⟩, by
      change (WittVector.equiv 3) u.1 = c
      rw [hu]; exact (WittVector.equiv 3).apply_symm_apply c⟩⟩

noncomputable def evalMvTrunc (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (N : ℕ) (F : Sring) : A.Carrier :=
  ∑ d ∈ mvLowFinset N, coeffAlgZ3 A (sCoeff d F) * ∏ idx : GenIdx, a idx ^ d idx

lemma prod_a_mem_max_pow {A : CoeffAlg 3 (ZMod 3)} {a : GenIdx → A.Carrier}
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) (d : GenIdx →₀ ℕ) :
    (∏ idx : GenIdx, a idx ^ d idx) ∈ IsLocalRing.maximalIdeal A.Carrier ^ mvDeg d := by
  have haux : ∀ T : Finset GenIdx,
      (∏ idx ∈ T, a idx ^ d idx) ∈
        IsLocalRing.maximalIdeal A.Carrier ^ (∑ idx ∈ T, d idx) := by
    intro T
    refine Finset.induction_on T (by simp) fun j T hjT ih => ?_
    rw [Finset.prod_insert hjT, Finset.sum_insert hjT, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ha j) (d j)) ih
  exact haux Finset.univ

lemma evalMvTrunc_cauchy (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) (F : Sring)
    {m n : ℕ} (hmn : m ≤ n) :
    evalMvTrunc A a m F - evalMvTrunc A a n F ∈ IsLocalRing.maximalIdeal A.Carrier ^ m := by
  have hsub : mvLowFinset m ⊆ mvLowFinset n := fun d hd =>
    mem_mvLowFinset.mpr (lt_of_lt_of_le (mem_mvLowFinset.mp hd) hmn)
  unfold evalMvTrunc
  rw [← Finset.sum_sdiff hsub]
  have hsp : ∀ x y : A.Carrier, y - (x + y) = -x := fun _ _ => by ring
  rw [hsp]
  refine Submodule.neg_mem _ (Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ ?_)
  have hge : m ≤ mvDeg d := by
    have := (Finset.mem_sdiff.mp hd).2; rw [mem_mvLowFinset] at this; omega
  exact Ideal.pow_le_pow_right hge (prod_a_mem_max_pow ha d)

noncomputable def evalMvFn (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) (F : Sring) : A.Carrier :=
  Classical.choose (adic_cauchy_limit (fun N => evalMvTrunc A a N F)
    (fun hmn => evalMvTrunc_cauchy A a ha F hmn))

lemma evalMvFn_spec (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) (F : Sring) (N : ℕ) :
    evalMvTrunc A a N F - evalMvFn A a ha F ∈ IsLocalRing.maximalIdeal A.Carrier ^ N :=
  Classical.choose_spec (adic_cauchy_limit (fun M => evalMvTrunc A a M F)
    (fun hmn => evalMvTrunc_cauchy A a ha F hmn)) N

lemma evalMvFn_eq_of_approx {A : CoeffAlg 3 (ZMod 3)} {a : GenIdx → A.Carrier}
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) {F : Sring} {y : A.Carrier}
    (hy : ∀ N : ℕ, evalMvTrunc A a N F - y ∈ IsLocalRing.maximalIdeal A.Carrier ^ N) :
    evalMvFn A a ha F = y := by
  refine sub_eq_zero.mp (adic_mem_eq_zero (IsLocalRing.maximalIdeal A.Carrier) fun N => ?_)
  have hsp : evalMvFn A a ha F - y =
      (evalMvTrunc A a N F - y) - (evalMvTrunc A a N F - evalMvFn A a ha F) := by ring
  rw [hsp]; exact Ideal.sub_mem _ (hy N) (evalMvFn_spec A a ha F N)

noncomputable def evalMvPS (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) : Sring →+* A.Carrier where
  toFun := evalMvFn A a ha
  map_zero' := evalMvFn_eq_of_approx ha fun N => by
    simp [evalMvTrunc]
  map_one' := evalMvFn_eq_of_approx ha fun N => by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have h1 : evalMvTrunc A a N 1 = 1 := by
        unfold evalMvTrunc
        rw [Finset.sum_eq_single 0]
        · simp [sCoeff]
        · intro d _ hd0
          have hc : sCoeff d 1 = 0 := by
            rw [sCoeff, ← map_one (MvPowerSeries.C (σ := GenIdx) (R := ℤ_[3])),
              MvPowerSeries.coeff_C_of_ne_zero hd0]
          rw [hc, map_zero, zero_mul]
        · intro h0; exact absurd (mem_mvLowFinset.mpr (by rw [mvDeg_zero]; omega)) h0
      rw [h1, sub_self]; exact Submodule.zero_mem _
  map_add' F G := evalMvFn_eq_of_approx ha fun N => by
    have htr : evalMvTrunc A a N (F + G) = evalMvTrunc A a N F + evalMvTrunc A a N G := by
      simp only [evalMvTrunc, sCoeff, map_add, add_mul, Finset.sum_add_distrib]
    have hsp : evalMvTrunc A a N (F + G) - (evalMvFn A a ha F + evalMvFn A a ha G) =
        (evalMvTrunc A a N F - evalMvFn A a ha F) +
          (evalMvTrunc A a N G - evalMvFn A a ha G) := by rw [htr]; ring
    rw [hsp]
    exact Ideal.add_mem _ (evalMvFn_spec A a ha F N) (evalMvFn_spec A a ha G N)
  map_mul' F G := evalMvFn_eq_of_approx ha fun N => by
    classical
    have hprod_tr : evalMvTrunc A a N F * evalMvTrunc A a N G - evalMvTrunc A a N (F * G) ∈
        IsLocalRing.maximalIdeal A.Carrier ^ N := by
      let S := mvLowFinset N ×ˢ mvLowFinset N
      let S₀ := (mvLowFinset N).biUnion Finset.antidiagonal
      have hS₀ : S₀ ⊆ S := fun p hp => by
        obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
        have hlt := mem_mvLowFinset.mp hd
        have hsum : mvDeg p.1 + mvDeg p.2 = mvDeg d := by
          rw [← mvDeg_add, Finset.mem_antidiagonal.mp hpd]
        exact Finset.mem_product.mpr
          ⟨mem_mvLowFinset.mpr (by omega), mem_mvLowFinset.mpr (by omega)⟩
      let term : (GenIdx →₀ ℕ) × (GenIdx →₀ ℕ) → A.Carrier := fun p =>
        (coeffAlgZ3 A (sCoeff p.1 F) * ∏ idx, a idx ^ p.1 idx) *
          (coeffAlgZ3 A (sCoeff p.2 G) * ∏ idx, a idx ^ p.2 idx)
      have hlhs : evalMvTrunc A a N F * evalMvTrunc A a N G = ∑ p ∈ S, term p := by
        unfold evalMvTrunc; rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hrhs : evalMvTrunc A a N (F * G) = ∑ p ∈ S₀, term p := by
        rw [Finset.sum_biUnion fun d₁ _ d₂ _ hne =>
          Finset.disjoint_left.mpr fun p h1 h2 =>
            hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))]
        unfold evalMvTrunc
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [sCoeff, MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr : (∏ idx : GenIdx, a idx ^ d idx) =
            (∏ idx, a idx ^ p.1 idx) * (∏ idx, a idx ^ p.2 idx) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun idx _ => ?_
          rw [← Finset.mem_antidiagonal.mp hp, Finsupp.add_apply, pow_add]
        simp only [term, hpr, map_mul]; ring
      rw [hlhs, hrhs, ← Finset.sum_sdiff hS₀, add_sub_cancel_right]
      refine Ideal.sum_mem _ fun p hp => ?_
      have hge : N ≤ mvDeg (p.1 + p.2) := by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_biUnion.mpr
          ⟨p.1 + p.2, mem_mvLowFinset.mpr hlt, Finset.mem_antidiagonal.mpr rfl⟩)
      have ht_eq : term p = coeffAlgZ3 A (sCoeff p.1 F) * coeffAlgZ3 A (sCoeff p.2 G) *
          ∏ idx, a idx ^ (p.1 + p.2) idx := by
        have hpr : (∏ idx, a idx ^ (p.1 + p.2) idx) =
            (∏ idx, a idx ^ p.1 idx) * (∏ idx, a idx ^ p.2 idx) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun idx _ => by rw [Finsupp.add_apply, pow_add]
        simp only [term, hpr]; ring
      rw [ht_eq]
      exact Ideal.mul_mem_left _ _
        (Ideal.pow_le_pow_right hge (prod_a_mem_max_pow ha (p.1 + p.2)))
    have hsp : evalMvTrunc A a N (F * G) - evalMvFn A a ha F * evalMvFn A a ha G =
        -(evalMvTrunc A a N F * evalMvTrunc A a N G - evalMvTrunc A a N (F * G)) +
          ((evalMvTrunc A a N F - evalMvFn A a ha F) * evalMvTrunc A a N G +
            evalMvFn A a ha F * (evalMvTrunc A a N G - evalMvFn A a ha G)) := by ring
    rw [hsp]
    exact Ideal.add_mem _ (Submodule.neg_mem _ hprod_tr)
      (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (evalMvFn_spec A a ha F N))
        (Ideal.mul_mem_left _ _ (evalMvFn_spec A a ha G N)))

lemma evalMvPS_C (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) (c : ℤ_[3]) :
    evalMvPS A a ha (MvPowerSeries.C c) = coeffAlgZ3 A c :=
  evalMvFn_eq_of_approx ha fun N => by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have htr : evalMvTrunc A a N (MvPowerSeries.C c) = coeffAlgZ3 A c := by
        unfold evalMvTrunc
        rw [Finset.sum_eq_single 0]
        · simp [sCoeff]
        · intro d _ hd0
          rw [sCoeff, MvPowerSeries.coeff_C_of_ne_zero hd0, map_zero, zero_mul]
        · intro h0; exact absurd (mem_mvLowFinset.mpr (by rw [mvDeg_zero]; omega)) h0
      rw [htr, sub_self]; exact Submodule.zero_mem _

lemma evalMvPS_X (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) (idx : GenIdx) :
    evalMvPS A a ha (MvPowerSeries.X idx) = a idx :=
  evalMvFn_eq_of_approx ha fun N => by
    rcases (show N = 0 ∨ N = 1 ∨ 2 ≤ N by omega) with rfl | rfl | hN
    · simp
    · have htr : evalMvTrunc A a 1 (MvPowerSeries.X idx) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd0 : d = 0 := mvDeg_eq_zero_iff.mp (by have := mem_mvLowFinset.mp hd; omega)
        subst hd0; simp [sCoeff, MvPowerSeries.coeff_zero_X]
      rw [htr, zero_sub, pow_one]; exact Submodule.neg_mem _ (ha idx)
    · have htr : evalMvTrunc A a N (MvPowerSeries.X idx) = a idx := by
        unfold evalMvTrunc
        rw [Finset.sum_eq_single (Finsupp.single idx 1)]
        · have hc : sCoeff (Finsupp.single idx 1) (MvPowerSeries.X idx) = 1 := by
            classical rw [sCoeff, MvPowerSeries.coeff_X, if_pos rfl]
          have hp : (∏ j : GenIdx, a j ^ (Finsupp.single idx 1) j) = a idx := by
            rw [Finset.prod_eq_single idx]
            · simp
            · intro j _ hji
              rw [Finsupp.single_eq_of_ne hji, pow_zero]
            · intro h; exact absurd (Finset.mem_univ idx) h
          rw [hc, map_one, one_mul, hp]
        · intro d _ hne
          have hc : sCoeff d (MvPowerSeries.X idx) = 0 := by
            classical rw [sCoeff, MvPowerSeries.coeff_X, if_neg hne]
          rw [hc, map_zero, zero_mul]
        · intro hnot
          exact absurd (mem_mvLowFinset.mpr (by rw [mvDeg_single]; omega)) hnot
      rw [htr, sub_self]; exact Submodule.zero_mem _

lemma evalMvPS_res (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) (F : Sring) :
    A.res (evalMvPS A a ha F) =
      PadicInt.toZMod ((MvPowerSeries.constantCoeff (σ := GenIdx) (R := ℤ_[3])) F) := by
  have h1 := evalMvFn_spec A a ha F 1
  rw [pow_one, ← A.ker_res, RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  change A.res (evalMvFn A a ha F) = _
  rw [← h1]
  have htr : evalMvTrunc A a 1 F =
      coeffAlgZ3 A ((MvPowerSeries.constantCoeff (σ := GenIdx) (R := ℤ_[3])) F) := by
    unfold evalMvTrunc
    rw [Finset.sum_eq_single 0]
    · simp [sCoeff, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    · intro d hd hd0
      exact absurd (mvDeg_eq_zero_iff.mp (by have := mem_mvLowFinset.mp hd; omega)) hd0
    · intro h0; exact absurd (mem_mvLowFinset.mpr (by rw [mvDeg_zero]; omega)) h0
  rw [htr, coeffAlg_res_z3]

lemma evalMvPS_map_max (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) {F : Sring}
    (hF : F ∈ IsLocalRing.maximalIdeal Sring) :
    evalMvPS A a ha F ∈ IsLocalRing.maximalIdeal A.Carrier := by
  rw [← A.ker_res, RingHom.mem_ker, evalMvPS_res, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact (sring_mem_max F).mp hF

lemma evalMvPS_map_max_pow (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier) (N : ℕ) {F : Sring}
    (hF : F ∈ IsLocalRing.maximalIdeal Sring ^ N) :
    evalMvPS A a ha F ∈ IsLocalRing.maximalIdeal A.Carrier ^ N := by
  have hle : (IsLocalRing.maximalIdeal Sring ^ N).map (evalMvPS A a ha) ≤
      IsLocalRing.maximalIdeal A.Carrier ^ N := by
    rw [Ideal.map_pow]
    exact ideal_pow_mono
      (Ideal.map_le_iff_le_comap.mpr fun x hx =>
        Ideal.mem_comap.mpr (evalMvPS_map_max A a ha hx)) N
  exact hle (Ideal.mem_map_of_mem _ hF)

lemma evalMvPS_unique (A : CoeffAlg 3 (ZMod 3)) (a : GenIdx → A.Carrier)
    (ha : ∀ idx, a idx ∈ IsLocalRing.maximalIdeal A.Carrier)
    (ψ : Sring →+* A.Carrier) (hloc : IsLocalHom ψ)
    (hstr : ψ.comp (MvPowerSeries.C.comp (WittVector.equiv 3).toRingHom) = A.str)
    (hX : ∀ idx : GenIdx, ψ (MvPowerSeries.X idx) = a idx) :
    ψ = evalMvPS A a ha := by
  have hC : ∀ c : ℤ_[3], ψ (MvPowerSeries.C c) = coeffAlgZ3 A c := fun c => by
    have h1 := congr_arg (fun φ : WittVector 3 (ZMod 3) →+* A.Carrier =>
      φ ((WittVector.equiv 3).symm c)) hstr
    change ψ (MvPowerSeries.C ((WittVector.equiv 3) ((WittVector.equiv 3).symm c))) =
      coeffAlgZ3 A c at h1
    rwa [RingEquiv.apply_symm_apply] at h1
  have hmax : ∀ x ∈ IsLocalRing.maximalIdeal Sring,
      ψ x ∈ IsLocalRing.maximalIdeal A.Carrier := fun x hx =>
    isLocalHom_map_max ψ hloc hx
  have hpow : ∀ (N : ℕ) {x : Sring}, x ∈ IsLocalRing.maximalIdeal Sring ^ N →
      ψ x ∈ IsLocalRing.maximalIdeal A.Carrier ^ N := fun N {x} hx => by
    have hle : (IsLocalRing.maximalIdeal Sring ^ N).map ψ ≤
        IsLocalRing.maximalIdeal A.Carrier ^ N := by
      rw [Ideal.map_pow]; exact ideal_pow_mono (Ideal.map_le_iff_le_comap.mpr hmax) N
    exact hle (Ideal.mem_map_of_mem ψ hx)
  ext F
  symm
  refine evalMvFn_eq_of_approx ha fun N => ?_
  have htr : ψ (sTrunc N F) = evalMvTrunc A a N F := by
    simp only [sTrunc, evalMvTrunc, sMonom, map_sum, map_mul, map_prod, map_pow, hC, hX]
  rw [← htr, ← map_sub]
  exact hpow N (by
    have := Submodule.neg_mem _ (sub_sTrunc_mem_max_pow N F)
    simpa only [neg_sub] using this)

/-- Finite quotient `A / 𝔪_A^N` and finite `3`-group `1 + M_2(𝔪)` in `GL_2(A / 𝔪_A^N)`. -/
lemma finite_coeffAlg_quot (A : CoeffAlg 3 (ZMod 3)) (N : ℕ) :
    Finite (A.Carrier ⧸ IsLocalRing.maximalIdeal A.Carrier ^ N) := by
  set M := IsLocalRing.maximalIdeal A.Carrier
  induction N with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    infer_instance
  | succ N ih =>
    have _ := ih
    have hfg : (M ^ N).FG := IsNoetherian.noetherian (M ^ N)
    obtain ⟨S, hS⟩ := hfg
    let _ : DecidableEq A.Carrier := Classical.decEq A.Carrier
    let liftZ : ZMod 3 → A.Carrier := fun r => (r.val : A.Carrier)
    have hkerM : M = RingHom.ker A.res := A.ker_res.symm
    have hmod : ∀ y ∈ M ^ N, ∃ c : S → ZMod 3,
        y - ∑ b : S, liftZ (c b) * b.1 ∈ M ^ (N + 1) := fun y hy => by
      rw [← hS] at hy
      refine Submodule.span_induction
        (fun b hb => ⟨fun s => if s.1 = b then 1 else 0, by
          have hsum : (∑ s : S, liftZ (if s.1 = b then 1 else 0) * s.1) = b := by
            rw [Finset.sum_eq_single ⟨b, hb⟩]
            · simp only [↓reduceIte, liftZ, ZMod.val_one 3, Nat.cast_one, one_mul]
            · intro s _ hne
              have : s.1 ≠ b := fun h => hne (Subtype.ext h)
              simp only [if_neg this, liftZ, ZMod.val_zero, Nat.cast_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum, sub_self]; exact Submodule.zero_mem _⟩)
        ⟨0, by simp [liftZ]⟩
        (fun u v _ _ ⟨cu, hcu⟩ ⟨cv, hcv⟩ => ⟨cu + cv, by
          have hstep : ∀ s : S,
              (liftZ (cu s) + liftZ (cv s) - liftZ ((cu + cv) s)) * s.1 ∈ M ^ (N + 1) :=
            fun s => by
              rw [pow_succ']
              refine Ideal.mul_mem_mul ?_ (hS ▸ Ideal.subset_span s.2)
              rw [hkerM, RingHom.mem_ker, map_sub, map_add]
              simp only [liftZ, map_natCast, ZMod.natCast_zmod_val, Pi.add_apply, sub_self]
          have hsp : (u + v) - ∑ s : S, liftZ ((cu + cv) s) * s.1 =
              (u - ∑ s : S, liftZ (cu s) * s.1) + (v - ∑ s : S, liftZ (cv s) * s.1) +
                ∑ s : S, (liftZ (cu s) + liftZ (cv s) - liftZ ((cu + cv) s)) * s.1 := by
            have hsum_eq : ∑ s : S, (liftZ (cu s) + liftZ (cv s) - liftZ ((cu + cv) s)) * s.1 =
                (∑ s : S, liftZ (cu s) * s.1) + (∑ s : S, liftZ (cv s) * s.1) -
                  ∑ s : S, liftZ ((cu + cv) s) * s.1 := by
              simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            rw [hsum_eq]; ring
          rw [hsp]
          exact Ideal.add_mem _ (Ideal.add_mem _ hcu hcv)
            (Ideal.sum_mem _ fun s _ => hstep s)⟩)
        (fun r u _ ⟨cu, hcu⟩ => ⟨fun s => A.res r * cu s, by
          change r * u - ∑ s : S, liftZ (A.res r * cu s) * s.1 ∈ M ^ (N + 1)
          have hstep : ∀ s : S,
              (r * liftZ (cu s) - liftZ (A.res r * cu s)) * s.1 ∈ M ^ (N + 1) := fun s => by
            rw [pow_succ']
            refine Ideal.mul_mem_mul ?_ (hS ▸ Ideal.subset_span s.2)
            rw [hkerM, RingHom.mem_ker, map_sub, map_mul]
            simp only [liftZ, map_natCast, ZMod.natCast_zmod_val, sub_self]
          have hsp : r * u - ∑ s : S, liftZ (A.res r * cu s) * s.1 =
              r * (u - ∑ s : S, liftZ (cu s) * s.1) +
                ∑ s : S, (r * liftZ (cu s) - liftZ (A.res r * cu s)) * s.1 := by
            have hsum_eq : ∑ s : S, (r * liftZ (cu s) - liftZ (A.res r * cu s)) * s.1 =
                r * (∑ s : S, liftZ (cu s) * s.1) - ∑ s : S, liftZ (A.res r * cu s) * s.1 := by
              simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
            rw [hsum_eq]; ring
          rw [hsp]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ r hcu)
            (Ideal.sum_mem _ fun s _ => hstep s)⟩)
        hy
    let repN : (A.Carrier ⧸ M ^ N) → A.Carrier :=
      fun q => Classical.choose (Ideal.Quotient.mk_surjective q)
    have hrepN : ∀ q, Ideal.Quotient.mk (M ^ N) (repN q) = q :=
      fun q => Classical.choose_spec (Ideal.Quotient.mk_surjective q)
    let comb : (A.Carrier ⧸ M ^ N) × (S → ZMod 3) → (A.Carrier ⧸ M ^ (N + 1)) := fun p =>
      Ideal.Quotient.mk (M ^ (N + 1)) (repN p.1 + ∑ s : S, liftZ (p.2 s) * s.1)
    refine Finite.of_surjective comb fun q => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    let q0 : A.Carrier ⧸ M ^ N := Ideal.Quotient.mk (M ^ N) x
    have hdiff : x - repN q0 ∈ M ^ N := Ideal.Quotient.eq.mp (hrepN q0).symm
    obtain ⟨c, hc⟩ := hmod (x - repN q0) hdiff
    refine ⟨(q0, c), Ideal.Quotient.eq.mpr ?_⟩
    have : repN q0 + (∑ s : S, liftZ (c s) * s.1) - x =
        -((x - repN q0) - ∑ s : S, liftZ (c s) * s.1) := by ring
    rw [this]; exact Submodule.neg_mem _ hc

noncomputable def sringRes : Sring →+* ZMod 3 :=
  (PadicInt.toZMod (p := 3)).comp (MvPowerSeries.constantCoeff (σ := GenIdx) (R := ℤ_[3]))

lemma ker_sringRes : RingHom.ker sringRes = IsLocalRing.maximalIdeal Sring := by
  ext F
  rw [sringRes, RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, sring_mem_max]
  rfl

noncomputable def sringCoeffAlg : CoeffAlg 3 (ZMod 3) where
  Carrier := Sring
  str := MvPowerSeries.C.comp (WittVector.equiv 3).toRingHom
  str_isLocal := ⟨fun w hw => by
    rw [RingHom.comp_apply, MvPowerSeries.isUnit_iff_constantCoeff,
      MvPowerSeries.constantCoeff_C] at hw
    exact ringEquiv_isUnit_preimage (WittVector.equiv 3) hw⟩
  res := sringRes
  res_comp_str := by
    have _ : IsLocalRing (WittVector 3 (ZMod 3)) := ringEquiv_isLocalRing (WittVector.equiv 3)
    exact local_ringHom_zmod3_unique _ _
  ker_res := ker_sringRes

lemma finite_sring_quot (N : ℕ) : Finite (Sring ⧸ IsLocalRing.maximalIdeal Sring ^ N) :=
  finite_coeffAlg_quot sringCoeffAlg N

lemma mat_entries_mem_mul {R : Type*} [CommRing R] {I J : Ideal R}
    {X Y : Matrix (Fin 2) (Fin 2) R}
    (hX : ∀ i j, X i j ∈ I) (hY : ∀ i j, Y i j ∈ J) (i j : Fin 2) :
    (X * Y) i j ∈ I * J := by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hX i k) (hY k j)

def unipGL2 (R : Type*) [CommRing R] (M : Ideal R) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) where
  carrier := {u | ∀ i j : Fin 2, u.1 i j - (1 : Matrix (Fin 2) (Fin 2) R) i j ∈ M}
  one_mem' i j := by simp
  mul_mem' {u v} hu hv i j := by
    have hid : u.1 * v.1 - 1 = (u.1 - 1) * (v.1 - 1) + (u.1 - 1) + (v.1 - 1) := by
      noncomm_ring
    change (u.1 * v.1 - 1) i j ∈ M
    rw [hid, Matrix.add_apply, Matrix.add_apply]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ (hu i j)) (hv i j)
    exact Ideal.mul_le_right (mat_entries_mem_mul hu hv i j)
  inv_mem' {u} hu i j := by
    have hid : u⁻¹.1 - 1 = -(u⁻¹.1 * (u.1 - 1)) := by
      have hmul : u⁻¹.1 * u.1 = 1 := u.inv_val
      calc u⁻¹.1 - 1 = u⁻¹.1 - u⁻¹.1 * u.1 := by rw [hmul]
        _ = -(u⁻¹.1 * (u.1 - 1)) := by noncomm_ring
    change (u⁻¹.1 - 1) i j ∈ M
    rw [hid, Matrix.neg_apply, Matrix.mul_apply]
    exact Submodule.neg_mem _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hu k j))

lemma unipGL2_isPGroup {R : Type*} [CommRing R] {M : Ideal R}
    (h3 : (3 : R) ∈ M) {N : ℕ} (hN : M ^ N = ⊥) :
    IsPGroup 3 (unipGL2 R M) := by
  intro ⟨u, hu⟩
  refine ⟨N, Subtype.ext (Units.ext ?_)⟩
  have hpow : ∀ k : ℕ, ∀ i j : Fin 2,
      ((u ^ (3 ^ k)).1 - (1 : Matrix (Fin 2) (Fin 2) R)) i j ∈ M ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp only [pow_zero, pow_one, Matrix.sub_apply, zero_add]
      exact hu i j
    | succ k ih =>
      intro i j
      set Y : Matrix (Fin 2) (Fin 2) R := (u ^ (3 ^ k)).1 - 1
      have hY1 : (u ^ (3 ^ k)).1 = 1 + Y := by simp [Y]
      have hcube : (u ^ (3 ^ (k + 1))).1 - 1 = (3 : R) • Y + (3 : R) • (Y * Y) + Y * Y * Y := by
        have hp : (u ^ (3 ^ (k + 1))).1 = ((u ^ (3 ^ k)).1) ^ 3 := by
          rw [pow_succ, pow_mul, Units.val_pow_eq_pow_val]
        rw [hp, hY1, show (3 : R) • Y = Y + Y + Y by ext a b; simp [Matrix.smul_apply]; ring,
          show (3 : R) • (Y * Y) = Y * Y + Y * Y + Y * Y by
            ext a b; simp [Matrix.smul_apply]; ring]
        noncomm_ring
      rw [hcube, Matrix.add_apply, Matrix.add_apply]
      have hY2 : ∀ a b, (Y * Y) a b ∈ M ^ (k + 1) := fun a b => by
        have hm : (Y * Y) a b ∈ M ^ ((k + 1) + (k + 1)) := by
          rw [pow_add]; exact mat_entries_mem_mul ih ih a b
        exact Ideal.pow_le_pow_right (by omega) hm
      have hY3 : (Y * Y * Y) i j ∈ M ^ (k + 2) := by
        have hm : (Y * Y * Y) i j ∈ M ^ ((k + 1) + (k + 1)) := by
          rw [pow_add]; exact mat_entries_mem_mul hY2 ih i j
        exact Ideal.pow_le_pow_right (by omega) hm
      have h1 : ((3 : R) • Y) i j ∈ M ^ (k + 2) := by
        rw [Matrix.smul_apply, smul_eq_mul, show k + 2 = 1 + (k + 1) by omega, pow_add, pow_one]
        exact Ideal.mul_mem_mul h3 (ih i j)
      have h2 : ((3 : R) • (Y * Y)) i j ∈ M ^ (k + 2) := by
        rw [Matrix.smul_apply, smul_eq_mul, show k + 2 = 1 + (k + 1) by omega, pow_add, pow_one]
        exact Ideal.mul_mem_mul h3 (hY2 i j)
      exact Ideal.add_mem _ (Ideal.add_mem _ h1 h2) hY3
  ext i j
  have hmem : ((u ^ (3 ^ N)).1 - 1) i j ∈ (⊥ : Ideal R) :=
    hN ▸ Ideal.pow_le_pow_right (Nat.le_succ N) (hpow N i j)
  exact sub_eq_zero.mp (Ideal.mem_bot.mp hmem)

lemma pullback_unipGL2 {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] [Finite R₁]
    (ι : R₀ →+* R₁) (hι : Function.Injective ι)
    (M : Ideal R₁) (h3 : (3 : R₁) ∈ M) {N : ℕ} (hN : M ^ N = ⊥)
    (ρ : G3 →* Matrix.GeneralLinearGroup (Fin 2) R₁)
    (hopen : IsOpen {g : G3 | ρ g = 1})
    (hunip : ∀ g : G3, ρ g ∈ unipGL2 R₁ M)
    (hgen : ∀ (k : Fin numGens) (i j : Fin 2), (ρ (frattiniGen k)).1 i j ∈ ι.range) :
    ∃ ρ₀ : G3 →* Matrix.GeneralLinearGroup (Fin 2) R₀,
      IsOpen {g : G3 | ρ₀ g = 1} ∧
      ∀ (g : G3) (i j : Fin 2), ι ((ρ₀ g).1 i j) = (ρ g).1 i j := by
  let f : G3 →* unipGL2 R₁ M := {
    toFun := fun g => ⟨ρ g, hunip g⟩
    map_one' := Subtype.ext ρ.map_one
    map_mul' := fun a b => Subtype.ext (ρ.map_mul a b) }
  have hfopen : IsOpen {g : G3 | f g = 1} := by
    have : {g : G3 | f g = 1} = {g : G3 | ρ g = 1} := by
      ext g; exact ⟨fun h => congr_arg Subtype.val h, fun h => Subtype.ext h⟩
    rwa [this]
  have hrange : ∀ (g : G3) (i j : Fin 2), (ρ g).1 i j ∈ ι.range := fun g => by
    have hmem := frattini_submonoid_generates (unipGL2_isPGroup h3 hN) f hfopen g
    refine Submonoid.closure_induction
      (motive := fun u _ => ∀ i j : Fin 2, u.1.1 i j ∈ ι.range)
      (fun u hu i j => by obtain ⟨k, rfl⟩ := hu; exact hgen k i j)
      (fun i j => ⟨(1 : Matrix (Fin 2) (Fin 2) R₀) i j, map_one_mat_apply ι i j⟩)
      (fun u v _ _ hu hv i j => by
        change (u.1.1 * v.1.1) i j ∈ ι.range
        rw [Matrix.mul_apply]
        exact ι.range.sum_mem fun k _ => ι.range.mul_mem (hu i k) (hv k j))
      hmem
  let entry : G3 → Matrix (Fin 2) (Fin 2) R₀ :=
    fun g i j => Classical.choose (hrange g i j)
  have hentry : ∀ g i j, ι (entry g i j) = (ρ g).1 i j :=
    fun g i j => Classical.choose_spec (hrange g i j)
  have hmul_e : ∀ g₁ g₂, entry (g₁ * g₂) = entry g₁ * entry g₂ := fun g₁ g₂ => by
    ext i j
    refine hι ?_
    rw [hentry, Matrix.mul_apply, map_sum]
    simp only [map_mul, hentry]
    rw [← Matrix.mul_apply]; rfl
  have hone_e : entry 1 = 1 := by
    ext i j; refine hι ?_
    rw [hentry, ρ.map_one]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  let ρ₀ : G3 →* Matrix.GeneralLinearGroup (Fin 2) R₀ := {
    toFun := fun g => {
      val := entry g
      inv := entry g⁻¹
      val_inv := by rw [← hmul_e, mul_inv_cancel, hone_e]
      inv_val := by rw [← hmul_e, inv_mul_cancel, hone_e] }
    map_one' := Units.ext hone_e
    map_mul' := fun a b => Units.ext (hmul_e a b) }
  have hker_eq : {g : G3 | ρ₀ g = 1} = {g : G3 | ρ g = 1} := by
    ext g
    refine ⟨fun h => Units.ext (Matrix.ext fun i j => ?_),
      fun h => Units.ext (Matrix.ext fun i j => hι ?_)⟩
    · have h0 : entry g i j = (1 : Matrix (Fin 2) (Fin 2) R₀) i j :=
        congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) R₀ => u.1 i j) h
      change (ρ g).1 i j = (1 : Matrix (Fin 2) (Fin 2) R₁) i j
      rw [← hentry g i j, h0, map_one_mat_apply]
    · have h1 : (ρ g).1 i j = (1 : Matrix (Fin 2) (Fin 2) R₁) i j :=
        congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) R₁ => u.1 i j) h
      change ι (entry g i j) = ι ((1 : Matrix (Fin 2) (Fin 2) R₀) i j)
      rw [hentry g i j, h1, map_one_mat_apply]
  exact ⟨ρ₀, hker_eq ▸ hopen, hentry⟩

noncomputable def liftGenVec (A : CoeffAlg 3 (ZMod 3))
    (ρ : G3 →* Matrix.GeneralLinearGroup (Fin 2) A.Carrier) : GenIdx → A.Carrier :=
  fun idx => (ρ (frattiniGen idx.1)).1 idx.2.1 idx.2.2 -
    (1 : Matrix (Fin 2) (Fin 2) A.Carrier) idx.2.1 idx.2.2

lemma liftGenVec_mem (A : CoeffAlg 3 (ZMod 3))
    (ρ : G3 →* Matrix.GeneralLinearGroup (Fin 2) A.Carrier)
    (hρ : IsFramedLift 3 (⊥ : IntermediateField ℚ_[3] AlgCl3) (ZMod 3) 1 A ρ)
    (idx : GenIdx) : liftGenVec A ρ idx ∈ IsLocalRing.maximalIdeal A.Carrier := by
  rw [← A.ker_res, RingHom.mem_ker, liftGenVec, map_sub, hρ.2]
  by_cases hij : idx.2.1 = idx.2.2
  · rw [hij]; simp
  · simp [Matrix.one_apply_ne hij]

def univJ : Ideal Sring where
  carrier := {F | ∀ (A : CoeffAlg 3 (ZMod 3))
    (ρ : G3 →* Matrix.GeneralLinearGroup (Fin 2) A.Carrier)
    (hρ : IsFramedLift 3 (⊥ : IntermediateField ℚ_[3] AlgCl3) (ZMod 3) 1 A ρ),
    evalMvPS A (liftGenVec A ρ) (liftGenVec_mem A ρ hρ) F = 0}
  add_mem' {x y} hx hy A ρ hρ := by rw [map_add, hx A ρ hρ, hy A ρ hρ, add_zero]
  zero_mem' _ _ _ := map_zero _
  smul_mem' r {x} hx A ρ hρ := by rw [smul_eq_mul, map_mul, hx A ρ hρ, mul_zero]

lemma isFramedLift_triv_ps :
    IsFramedLift 3 (⊥ : IntermediateField ℚ_[3] AlgCl3) (ZMod 3) 1 psCoeffAlg 1 :=
  ⟨fun _ _ _ _ => ⟨Set.univ, Filter.univ_mem, fun _ _ => by simp⟩,
    fun _ i j => map_one_mat_apply psCoeffAlg.res i j⟩

lemma univJ_le_max : univJ ≤ IsLocalRing.maximalIdeal Sring := fun F hF => by
  have h0 := hF psCoeffAlg 1 isFramedLift_triv_ps
  have hres := evalMvPS_res psCoeffAlg (liftGenVec psCoeffAlg 1)
    (liftGenVec_mem psCoeffAlg 1 isFramedLift_triv_ps) F
  rw [h0, map_zero] at hres
  rw [← ker_sringRes, RingHom.mem_ker]
  exact hres.symm

def HasArtinRep (K : Ideal Sring) : Prop :=
  (∃ N : ℕ, IsLocalRing.maximalIdeal Sring ^ N ≤ K) ∧
  K ≤ IsLocalRing.maximalIdeal Sring ∧
  univJ ≤ K ∧
  ∃ ρ : G3 →* Matrix.GeneralLinearGroup (Fin 2) (Sring ⧸ K),
    IsOpen {g : G3 | ρ g = 1} ∧
    (∀ g : G3, ρ g ∈ unipGL2 (Sring ⧸ K)
      ((IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk K))) ∧
    (∀ (k : Fin numGens) (i j : Fin 2),
      (ρ (frattiniGen k)).1 i j = Ideal.Quotient.mk K
        ((1 : Matrix (Fin 2) (Fin 2) Sring) i j + MvPowerSeries.X (k, i, j)))

lemma sring_quot_finite_and_nilp {K : Ideal Sring} {N : ℕ}
    (hN : IsLocalRing.maximalIdeal Sring ^ N ≤ K) :
    Finite (Sring ⧸ K) ∧
      (3 : Sring ⧸ K) ∈ (IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk K) ∧
      ((IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk K)) ^ N = ⊥ := by
  have _ : Finite (Sring ⧸ IsLocalRing.maximalIdeal Sring ^ N) := finite_sring_quot N
  refine ⟨Finite.of_surjective (Ideal.Quotient.factor hN) (Ideal.Quotient.factor_surjective hN),
    (quot_mem_map_iff K _ _).mpr ⟨3, sring_C_three_mem_max, map_ofNat _ 3⟩, ?_⟩
  rw [← Ideal.map_pow, eq_bot_iff]
  intro q hq
  obtain ⟨x, hx, rfl⟩ := (quot_mem_map_iff K _ q).mp hq
  exact (Submodule.mem_bot _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hN hx))

def gl2_map_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin 2) S :=
  Units.map (RingHom.mapMatrix φ).toMonoidHom

lemma hasArtinRep_sup {K L : Ideal Sring} (hK : HasArtinRep K)
    (hKL : K ≤ L) (hLmax : L ≤ IsLocalRing.maximalIdeal Sring) :
    HasArtinRep L := by
  obtain ⟨⟨N, hN⟩, _, hJK, ρ, hopen, hunip, hgen⟩ := hK
  let π : Sring ⧸ K →+* Sring ⧸ L := Ideal.Quotient.factor hKL
  let ρL : G3 →* Matrix.GeneralLinearGroup (Fin 2) (Sring ⧸ L) := (gl2_map_hom π).comp ρ
  refine ⟨⟨N, hN.trans hKL⟩, hLmax, hJK.trans hKL, ρL, ?_, ?_, ?_⟩
  · refine isOpen_of_one_nhds_sub ρL.ker
      (Filter.mem_of_superset (hopen.mem_nhds ρ.map_one) fun g hg => ?_)
    change (gl2_map_hom π) (ρ g) = 1
    rw [hg, map_one]
  · intro g i j
    obtain ⟨m, hm, hm_eq⟩ := (quot_mem_map_iff K _ _).mp (hunip g i j)
    refine (quot_mem_map_iff L _ _).mpr ⟨m, hm, ?_⟩
    have hval : (ρL g).1 i j = π ((ρ g).1 i j) := rfl
    rw [hval, ← map_one_mat_apply π i j, ← map_sub, ← hm_eq]; rfl
  · intro k i j
    have hval : (ρL (frattiniGen k)).1 i j = π ((ρ (frattiniGen k)).1 i j) := rfl
    rw [hval, hgen]; rfl

lemma hasArtinRep_unique {K : Ideal Sring} {N : ℕ}
    (hN : IsLocalRing.maximalIdeal Sring ^ N ≤ K)
    {ρ₁ ρ₂ : G3 →* Matrix.GeneralLinearGroup (Fin 2) (Sring ⧸ K)}
    (ho₁ : IsOpen {g : G3 | ρ₁ g = 1}) (ho₂ : IsOpen {g : G3 | ρ₂ g = 1})
    (hu₁ : ∀ g, ρ₁ g ∈ unipGL2 (Sring ⧸ K)
      ((IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk K)))
    (hu₂ : ∀ g, ρ₂ g ∈ unipGL2 (Sring ⧸ K)
      ((IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk K)))
    (hgen : ∀ k : Fin numGens, ρ₁ (frattiniGen k) = ρ₂ (frattiniGen k)) :
    ρ₁ = ρ₂ := by
  obtain ⟨hfin, h3, hnilp⟩ := sring_quot_finite_and_nilp hN
  have _ := hfin
  set U := unipGL2 (Sring ⧸ K) ((IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk K))
  have hPU : IsPGroup 3 U := unipGL2_isPGroup h3 hnilp
  have hPprod : IsPGroup 3 (U × U) := fun p => by
    obtain ⟨a, ha⟩ := hPU p.1
    obtain ⟨b, hb⟩ := hPU p.2
    refine ⟨max a b, Prod.ext ?_ ?_⟩
    · change (p.1 ^ (3 ^ max a b)) = 1
      rw [show max a b = a + (max a b - a) by omega, pow_add, pow_mul, ha, one_pow]
    · change (p.2 ^ (3 ^ max a b)) = 1
      rw [show max a b = b + (max a b - b) by omega, pow_add, pow_mul, hb, one_pow]
  let f : G3 →* U × U := {
    toFun := fun g => (⟨ρ₁ g, hu₁ g⟩, ⟨ρ₂ g, hu₂ g⟩)
    map_one' := by ext <;> simp
    map_mul' := fun a b => by ext <;> simp }
  have hfopen : IsOpen {g : G3 | f g = 1} := by
    have : {g : G3 | f g = 1} = {g : G3 | ρ₁ g = 1} ∩ {g : G3 | ρ₂ g = 1} := by
      ext g
      exact ⟨fun h => ⟨congr_arg (fun p : U × U => p.1.1) h,
          congr_arg (fun p : U × U => p.2.1) h⟩,
        fun ⟨h1, h2⟩ => Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
    rw [this]; exact ho₁.inter ho₂
  ext g : 1
  have hmem := frattini_submonoid_generates hPprod f hfopen g
  exact Submonoid.closure_induction (motive := fun p _ => p.1.1 = p.2.1)
    (fun p hp => by obtain ⟨k, rfl⟩ := hp; exact hgen k)
    rfl (fun _ _ _ _ h1 h2 => by change _ * _ = _ * _; rw [h1, h2]) hmem

lemma hasArtinRep_inf {K₁ K₂ : Ideal Sring} (h₁ : HasArtinRep K₁) (h₂ : HasArtinRep K₂) :
    HasArtinRep (K₁ ⊓ K₂) := by
  obtain ⟨⟨N₁, hN₁⟩, hmax₁, hJ₁, ρ₁, ho₁, hu₁, hg₁⟩ := h₁
  obtain ⟨⟨N₂, hN₂⟩, _, hJ₂, ρ₂, ho₂, hu₂, hg₂⟩ := h₂
  set N := max N₁ N₂
  have hpow : IsLocalRing.maximalIdeal Sring ^ N ≤ K₁ ⊓ K₂ :=
    le_inf ((Ideal.pow_le_pow_right (le_max_left _ _)).trans hN₁)
      ((Ideal.pow_le_pow_right (le_max_right _ _)).trans hN₂)
  obtain ⟨hf₁, h3₁, hn₁⟩ := sring_quot_finite_and_nilp
    ((Ideal.pow_le_pow_right (le_max_left N₁ N₂)).trans hN₁)
  obtain ⟨hf₂, h3₂, hn₂⟩ := sring_quot_finite_and_nilp
    ((Ideal.pow_le_pow_right (le_max_right N₁ N₂)).trans hN₂)
  have _ := hf₁; have _ := hf₂
  let R₁ := (Sring ⧸ K₁) × (Sring ⧸ K₂)
  let ι : Sring ⧸ (K₁ ⊓ K₂) →+* R₁ :=
    (Ideal.Quotient.factor (inf_le_left : K₁ ⊓ K₂ ≤ K₁)).prod
      (Ideal.Quotient.factor (inf_le_right : K₁ ⊓ K₂ ≤ K₂))
  have hι : Function.Injective ι := fun x y h => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.mpr ⟨Ideal.Quotient.eq.mp (congr_arg Prod.fst h),
      Ideal.Quotient.eq.mp (congr_arg Prod.snd h)⟩
  set M₁ := (IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk K₁)
  set M₂ := (IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk K₂)
  let M : Ideal R₁ := Ideal.prod M₁ M₂
  have h3M : (3 : R₁) ∈ M := ⟨h3₁, h3₂⟩
  have hMN : M ^ N = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    have h1 : p.1 ∈ M₁ ^ N := by
      have : p.1 ∈ (M ^ N).map (RingHom.fst _ _) := Ideal.mem_map_of_mem _ hp
      rw [Ideal.map_pow] at this
      exact ideal_pow_mono (Ideal.map_le_iff_le_comap.mpr fun q (hq : q ∈ M) => hq.1) N this
    have h2 : p.2 ∈ M₂ ^ N := by
      have : p.2 ∈ (M ^ N).map (RingHom.snd _ _) := Ideal.mem_map_of_mem _ hp
      rw [Ideal.map_pow] at this
      exact ideal_pow_mono (Ideal.map_le_iff_le_comap.mpr fun q (hq : q ∈ M) => hq.2) N this
    rw [hn₁] at h1; rw [hn₂] at h2
    exact (Submodule.mem_bot _).mpr
      (Prod.ext ((Submodule.mem_bot _).mp h1) ((Submodule.mem_bot _).mp h2))
  have h1_fst : ∀ i j : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) R₁) i j).1 =
      (1 : Matrix (Fin 2) (Fin 2) (Sring ⧸ K₁)) i j := fun i j =>
    map_one_mat_apply (RingHom.fst (Sring ⧸ K₁) (Sring ⧸ K₂)) i j
  have h1_snd : ∀ i j : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) R₁) i j).2 =
      (1 : Matrix (Fin 2) (Fin 2) (Sring ⧸ K₂)) i j := fun i j =>
    map_one_mat_apply (RingHom.snd (Sring ⧸ K₁) (Sring ⧸ K₂)) i j
  have hmul_fst : ∀ (A B : Matrix (Fin 2) (Fin 2) R₁) (i j : Fin 2),
      ((A * B) i j).1 = ∑ s : Fin 2, (A i s).1 * (B s j).1 := fun A B i j => by
    rw [Matrix.mul_apply, Prod.fst_sum]; rfl
  have hmul_snd : ∀ (A B : Matrix (Fin 2) (Fin 2) R₁) (i j : Fin 2),
      ((A * B) i j).2 = ∑ s : Fin 2, (A i s).2 * (B s j).2 := fun A B i j => by
    rw [Matrix.mul_apply, Prod.snd_sum]; rfl
  let ρ : G3 →* Matrix.GeneralLinearGroup (Fin 2) R₁ := {
    toFun := fun g => {
      val := fun i j => ((ρ₁ g).1 i j, (ρ₂ g).1 i j)
      inv := fun i j => ((ρ₁ g)⁻¹.1 i j, (ρ₂ g)⁻¹.1 i j)
      val_inv := Matrix.ext fun i j => Prod.ext
        ((hmul_fst _ _ i j).trans
          ((congr_arg (fun m : Matrix (Fin 2) (Fin 2) _ => m i j) (ρ₁ g).mul_inv).trans
            (h1_fst i j).symm))
        ((hmul_snd _ _ i j).trans
          ((congr_arg (fun m : Matrix (Fin 2) (Fin 2) _ => m i j) (ρ₂ g).mul_inv).trans
            (h1_snd i j).symm))
      inv_val := Matrix.ext fun i j => Prod.ext
        ((hmul_fst _ _ i j).trans
          ((congr_arg (fun m : Matrix (Fin 2) (Fin 2) _ => m i j) (ρ₁ g).inv_mul).trans
            (h1_fst i j).symm))
        ((hmul_snd _ _ i j).trans
          ((congr_arg (fun m : Matrix (Fin 2) (Fin 2) _ => m i j) (ρ₂ g).inv_mul).trans
            (h1_snd i j).symm)) }
    map_one' := Units.ext (Matrix.ext fun i j => Prod.ext
      (by
        change (ρ₁ 1).1 i j = ((1 : Matrix (Fin 2) (Fin 2) R₁) i j).1
        rw [ρ₁.map_one, h1_fst]; rfl)
      (by
        change (ρ₂ 1).1 i j = ((1 : Matrix (Fin 2) (Fin 2) R₁) i j).2
        rw [ρ₂.map_one, h1_snd]; rfl))
    map_mul' := fun a b => Units.ext (Matrix.ext fun i j => Prod.ext
      (((congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) _ => u.1 i j)
          (ρ₁.map_mul a b)).trans Matrix.mul_apply).trans
        (hmul_fst (fun r s => ((ρ₁ a).1 r s, (ρ₂ a).1 r s))
          (fun r s => ((ρ₁ b).1 r s, (ρ₂ b).1 r s)) i j).symm)
      (((congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) _ => u.1 i j)
          (ρ₂.map_mul a b)).trans Matrix.mul_apply).trans
        (hmul_snd (fun r s => ((ρ₁ a).1 r s, (ρ₂ a).1 r s))
          (fun r s => ((ρ₁ b).1 r s, (ρ₂ b).1 r s)) i j).symm)) }
  have hρ_open : IsOpen {g : G3 | ρ g = 1} := by
    have heq : {g : G3 | ρ g = 1} = {g : G3 | ρ₁ g = 1} ∩ {g : G3 | ρ₂ g = 1} := by
      ext g
      refine ⟨fun h => ⟨Units.ext (Matrix.ext fun i j => ?_),
        Units.ext (Matrix.ext fun i j => ?_)⟩,
        fun ⟨ha, hb⟩ => Units.ext (Matrix.ext fun i j => Prod.ext ?_ ?_)⟩
      · have h0 := congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) R₁ => (u.1 i j).1) h
        change (ρ₁ g).1 i j = ((1 : Matrix (Fin 2) (Fin 2) R₁) i j).1 at h0
        rwa [h1_fst] at h0
      · have h0 := congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 2) R₁ => (u.1 i j).2) h
        change (ρ₂ g).1 i j = ((1 : Matrix (Fin 2) (Fin 2) R₁) i j).2 at h0
        rwa [h1_snd] at h0
      · change (ρ₁ g).1 i j = ((1 : Matrix (Fin 2) (Fin 2) R₁) i j).1
        rw [ha, h1_fst]; rfl
      · change (ρ₂ g).1 i j = ((1 : Matrix (Fin 2) (Fin 2) R₁) i j).2
        rw [hb, h1_snd]; rfl
    rw [heq]; exact ho₁.inter ho₂
  have hρ_unip : ∀ g : G3, ρ g ∈ unipGL2 R₁ M := fun g i j => by
    refine ⟨?_, ?_⟩
    · change (ρ₁ g).1 i j - ((1 : Matrix (Fin 2) (Fin 2) R₁) i j).1 ∈ M₁
      rw [h1_fst]; exact hu₁ g i j
    · change (ρ₂ g).1 i j - ((1 : Matrix (Fin 2) (Fin 2) R₁) i j).2 ∈ M₂
      rw [h1_snd]; exact hu₂ g i j
  have hρ_gen : ∀ k i j, (ρ (frattiniGen k)).1 i j ∈ ι.range := fun k i j =>
    ⟨Ideal.Quotient.mk (K₁ ⊓ K₂)
      ((1 : Matrix (Fin 2) (Fin 2) Sring) i j + MvPowerSeries.X (k, i, j)),
      Prod.ext (hg₁ k i j).symm (hg₂ k i j).symm⟩
  obtain ⟨ρ₀, ho₀, hlift⟩ := pullback_unipGL2 ι hι M h3M hMN ρ hρ_open hρ_unip hρ_gen
  refine ⟨⟨N, hpow⟩, inf_le_left.trans hmax₁, le_inf hJ₁ hJ₂, ρ₀, ho₀, fun g i j => ?_,
    fun k i j => ?_⟩
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((ρ₀ g).1 i j)
    rw [← hx, ← map_one_mat_apply (Ideal.Quotient.mk (K₁ ⊓ K₂)) i j, ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    have hm1 : Ideal.Quotient.mk K₁ (x - (1 : Matrix (Fin 2) (Fin 2) Sring) i j) ∈ M₁ := by
      have he1 : Ideal.Quotient.mk K₁ x = (ρ₁ g).1 i j := by
        have := congr_arg Prod.fst (hlift g i j)
        rw [← hx] at this; exact this
      rw [map_sub, he1, map_one_mat_apply]; exact hu₁ g i j
    obtain ⟨m, hm, hmeq⟩ := (quot_mem_map_iff K₁ _ _).mp hm1
    have hdiff : x - (1 : Matrix (Fin 2) (Fin 2) Sring) i j - m ∈ K₁ :=
      Ideal.Quotient.eq.mp hmeq.symm
    have hadd : x - (1 : Matrix (Fin 2) (Fin 2) Sring) i j =
        m + (x - (1 : Matrix (Fin 2) (Fin 2) Sring) i j - m) := by ring
    rw [hadd]; exact Ideal.add_mem _ hm (hmax₁ hdiff)
  · refine hι ?_
    rw [hlift]
    exact Prod.ext (hg₁ k i j) (hg₂ k i j)

lemma hasArtinRep_max : HasArtinRep (IsLocalRing.maximalIdeal Sring) :=
  ⟨⟨1, by rw [pow_one]⟩, le_rfl, univJ_le_max, 1, by simp,
    fun _ i j => by simp,
    fun k i j => by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (sring_X_mem_max (k, i, j)),
        add_zero, map_one_mat_apply]; rfl⟩

lemma hasArtinRep_of_lift (A : CoeffAlg 3 (ZMod 3))
    (ρ : G3 →* Matrix.GeneralLinearGroup (Fin 2) A.Carrier)
    (hρ : IsFramedLift 3 (⊥ : IntermediateField ℚ_[3] AlgCl3) (ZMod 3) 1 A ρ)
    (N : ℕ) (hN : 1 ≤ N) :
    HasArtinRep (RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal A.Carrier ^ N)).comp
      (evalMvPS A (liftGenVec A ρ) (liftGenVec_mem A ρ hρ)))) := by
  set MA := IsLocalRing.maximalIdeal A.Carrier
  have hkerMA : MA = RingHom.ker A.res := A.ker_res.symm
  set φ := evalMvPS A (liftGenVec A ρ) (liftGenVec_mem A ρ hρ)
  let π : A.Carrier →+* A.Carrier ⧸ MA ^ N := Ideal.Quotient.mk (MA ^ N)
  let ψ : Sring →+* A.Carrier ⧸ MA ^ N := π.comp φ
  set K := RingHom.ker ψ
  have hpow : IsLocalRing.maximalIdeal Sring ^ N ≤ K := fun F hF => by
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact evalMvPS_map_max_pow A _ _ N hF
  have hKmax : K ≤ IsLocalRing.maximalIdeal Sring := fun F hF => by
    have hmem : φ F ∈ MA := Ideal.pow_le_self (by omega)
      (Ideal.Quotient.eq_zero_iff_mem.mp hF)
    rw [hkerMA, RingHom.mem_ker, evalMvPS_res] at hmem
    rw [← ker_sringRes, RingHom.mem_ker]; exact hmem
  have hJK : univJ ≤ K := fun F hF => by
    change π (φ F) = 0; rw [hF A ρ hρ, map_zero]
  have _ : Finite (A.Carrier ⧸ MA ^ N) := finite_coeffAlg_quot A N
  let ι : Sring ⧸ K →+* A.Carrier ⧸ MA ^ N := RingHom.kerLift ψ
  have hι : Function.Injective ι := RingHom.kerLift_injective ψ
  set MQ : Ideal (A.Carrier ⧸ MA ^ N) := MA.map π
  have h3Q : (3 : A.Carrier ⧸ MA ^ N) ∈ MQ :=
    (quot_mem_map_iff (MA ^ N) MA _).mpr ⟨3, coeffAlg_three_mem_max A, map_ofNat π 3⟩
  have hMQN : MQ ^ N = ⊥ := by
    rw [← Ideal.map_pow, eq_bot_iff]
    intro q hq
    obtain ⟨x, hx, rfl⟩ := (quot_mem_map_iff (MA ^ N) (MA ^ N) q).mp hq
    exact (Submodule.mem_bot _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  let ρN : G3 →* Matrix.GeneralLinearGroup (Fin 2) (A.Carrier ⧸ MA ^ N) :=
    (gl2_map_hom π).comp ρ
  have hρN_val : ∀ g i j, (ρN g).1 i j = π ((ρ g).1 i j) := fun _ _ _ => rfl
  have hρN_open : IsOpen {g : G3 | ρN g = 1} := by
    choose Uf hUf hUmem using fun p : Fin 2 × Fin 2 => hρ.1 p.1 p.2 1 N
    have hinter : (⋂ p : Fin 2 × Fin 2, Uf p) ∈ nhds (1 : G3) := Filter.iInter_mem.mpr hUf
    refine isOpen_of_one_nhds_sub ρN.ker (Filter.mem_of_superset hinter fun g hg => ?_)
    refine Units.ext (Matrix.ext fun i j => ?_)
    have hm := hUmem (i, j) g (Set.mem_iInter.mp hg (i, j))
    rw [ρ.map_one] at hm
    rw [hρN_val, Ideal.Quotient.eq.mpr hm]; exact map_one_mat_apply π i j
  have hρN_unip : ∀ g : G3, ρN g ∈ unipGL2 (A.Carrier ⧸ MA ^ N) MQ := fun g i j => by
    rw [hρN_val, ← map_one_mat_apply π i j, ← map_sub]
    refine Ideal.mem_map_of_mem π ?_
    rw [hkerMA, RingHom.mem_ker, map_sub, hρ.2, map_one_mat_apply]; exact sub_self _
  have hρN_gen : ∀ k i j, (ρN (frattiniGen k)).1 i j ∈ ι.range := fun k i j => by
    refine ⟨Ideal.Quotient.mk K
      ((1 : Matrix (Fin 2) (Fin 2) Sring) i j + MvPowerSeries.X (k, i, j)), ?_⟩
    rw [hρN_val]
    change π (φ ((1 : Matrix (Fin 2) (Fin 2) Sring) i j + MvPowerSeries.X (k, i, j))) =
      π ((ρ (frattiniGen k)).1 i j)
    rw [map_add, evalMvPS_X, map_one_mat_apply]; simp [liftGenVec]
  obtain ⟨ρ₀, ho₀, hlift⟩ := pullback_unipGL2 ι hι MQ h3Q hMQN ρN hρN_open hρN_unip hρN_gen
  refine ⟨⟨N, hpow⟩, hKmax, hJK, ρ₀, ho₀, fun g i j => ?_, fun k i j => ?_⟩
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((ρ₀ g).1 i j)
    rw [← hx, ← map_one_mat_apply (Ideal.Quotient.mk K) i j, ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    have hφx : π (φ x) = π ((ρ g).1 i j) := by
      have hl := hlift g i j; rw [← hx, hρN_val] at hl; exact hl
    have hsub : φ x - (ρ g).1 i j ∈ MA := Ideal.pow_le_self (by omega)
      (Ideal.Quotient.eq.mp hφx)
    rw [hkerMA, RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
    rw [← ker_sringRes, RingHom.mem_ker, map_sub,
      show sringRes x = A.res (φ x) from (evalMvPS_res A _ _ x).symm,
      hsub, hρ.2, map_one_mat_apply]; exact sub_self _
  · refine hι ?_
    rw [hlift, hρN_val]
    change π ((ρ (frattiniGen k)).1 i j) =
      π (φ ((1 : Matrix (Fin 2) (Fin 2) Sring) i j + MvPowerSeries.X (k, i, j)))
    rw [map_add, evalMvPS_X, map_one_mat_apply]; simp [liftGenVec]

/-- Finite-quotient König–Chevalley lemma for complete local rings. -/
lemma finite_iInter_nonempty {α : Type*} [Finite α] (B : ℕ → Set α)
    (hanti : Antitone B) (hne : ∀ n : ℕ, (B n).Nonempty) :
    (⋂ n : ℕ, B n).Nonempty := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let S : ℕ → Finset α := fun n => (B n).toFinset
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hper : ∀ a : α, ∃ n : ℕ, a ∉ B n := fun a => by
    by_contra hall; push Not at hall
    have : a ∈ (∅ : Set α) := hempty ▸ Set.mem_iInter.mpr hall
    exact this
  choose nf hnf using hper
  let N : ℕ := Finset.univ.sup nf
  obtain ⟨a, ha⟩ := hne N
  exact hnf a (hanti (Finset.le_sup (Finset.mem_univ a)) ha)

lemma chevalley_lemma (L : ℕ → Ideal Sring) (hanti : Antitone L)
    (hpow : ∀ N : ℕ, IsLocalRing.maximalIdeal Sring ^ (N + 1) ≤ L N) (m : ℕ) :
    ∃ N : ℕ, L N ≤ (⨅ k : ℕ, L k) ⊔ IsLocalRing.maximalIdeal Sring ^ m := by
  set M := IsLocalRing.maximalIdeal Sring
  set J : Ideal Sring := ⨅ k : ℕ, L k
  let π : ∀ k : ℕ, Sring →+* Sring ⧸ M ^ k := fun k => Ideal.Quotient.mk (M ^ k)
  by_contra hall
  push Not at hall
  have _ : ∀ k : ℕ, Finite (Sring ⧸ M ^ k) := finite_sring_quot
  let B0 : ℕ → Set (Sring ⧸ M ^ m) := fun N => (π m '' (L N : Set Sring)) \ (π m '' (J : Set Sring))
  have hB0_anti : Antitone B0 := fun a b hab x hx =>
    ⟨by obtain ⟨y, hy, rfl⟩ := hx.1; exact ⟨y, hanti hab hy, rfl⟩, hx.2⟩
  have hB0_ne : ∀ N : ℕ, (B0 N).Nonempty := fun N => by
    have hex : ∃ y ∈ L N, y ∉ J ⊔ M ^ m := by
      by_contra hle; push Not at hle; exact hall N hle
    obtain ⟨y, hy, hynot⟩ := hex
    refine ⟨π m y, ⟨y, hy, rfl⟩, ?_⟩
    rintro ⟨j, hj, hjy⟩
    have hdiff : y - j ∈ M ^ m := Ideal.Quotient.eq.mp hjy.symm
    have hsum : y = j + (y - j) := by ring
    exact hynot (hsum ▸ Submodule.add_mem_sup hj hdiff)
  obtain ⟨xm, hxm⟩ := finite_iInter_nonempty B0 hB0_anti hB0_ne
  have hstep : ∀ (j : ℕ) (x : Sring ⧸ M ^ (m + j)),
      (∀ N : ℕ, x ∈ π (m + j) '' (L N : Set Sring)) →
      ∃ z : Sring ⧸ M ^ (m + (j + 1)),
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) z = x ∧
        ∀ N : ℕ, z ∈ π (m + (j + 1)) '' (L N : Set Sring) := by
    intro j x hx
    let F : ℕ → Set (Sring ⧸ M ^ (m + (j + 1))) := fun N =>
      {z | Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) z = x ∧
        z ∈ π (m + (j + 1)) '' (L N : Set Sring)}
    have hF_anti : Antitone F := fun a b hab z hz =>
      ⟨hz.1, by obtain ⟨y, hy, rfl⟩ := hz.2; exact ⟨y, hanti hab hy, rfl⟩⟩
    have hF_ne : ∀ N : ℕ, (F N).Nonempty := fun N => by
      obtain ⟨y, hy, hyx⟩ := hx N
      exact ⟨π (m + (j + 1)) y, hyx, ⟨y, hy, rfl⟩⟩
    obtain ⟨z, hz⟩ := finite_iInter_nonempty F hF_anti hF_ne
    exact ⟨z, (Set.mem_iInter.mp hz 0).1, fun N => (Set.mem_iInter.mp hz N).2⟩
  let xseq : ∀ j : ℕ, {x : Sring ⧸ M ^ (m + j) //
      ∀ N : ℕ, x ∈ π (m + j) '' (L N : Set Sring)} :=
    Nat.rec ⟨xm, fun N => (Set.mem_iInter.mp hxm N).1⟩ fun j prev =>
      let hs := hstep j prev.1 prev.2
      ⟨Classical.choose hs, (Classical.choose_spec hs).2⟩
  have hx_compat : ∀ j : ℕ,
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)) (xseq (j + 1)).1 = (xseq j).1 :=
    fun j => (Classical.choose_spec (hstep j (xseq j).1 (xseq j).2)).1
  let f : ℕ → Sring := fun j => Classical.choose (Ideal.Quotient.mk_surjective (xseq j).1)
  have hf_mk : ∀ j : ℕ, π (m + j) (f j) = (xseq j).1 :=
    fun j => Classical.choose_spec (Ideal.Quotient.mk_surjective (xseq j).1)
  have hf_step : ∀ j : ℕ, f j - f (j + 1) ∈ M ^ (m + j) := fun j =>
    Ideal.Quotient.eq.mp ((hf_mk j).trans ((hx_compat j).symm.trans
      (congr_arg (Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega))) (hf_mk (j + 1)).symm)))
  have hf_cau : ∀ {i j : ℕ}, i ≤ j → f i - f j ∈ M ^ (m + i) := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction d with
    | zero => simp
    | succ d ihd =>
      have hsp : f i - f (i + (d + 1)) = (f i - f (i + d)) + (f (i + d) - f (i + d + 1)) := by
        rw [show i + (d + 1) = i + d + 1 by omega]; ring
      rw [hsp]
      exact Ideal.add_mem _ ihd
        (Ideal.pow_le_pow_right (by omega) (hf_step (i + d)))
  obtain ⟨y, hy⟩ := adic_cauchy_limit (fun k => f k)
    (fun {i j} hij => Ideal.pow_le_pow_right (by omega) (hf_cau hij))
  have hy_better : ∀ j : ℕ, f j - y ∈ M ^ (m + j) := fun j => by
    have hsp : f j - y = (f j - f (m + j)) + (f (m + j) - y) := by ring
    rw [hsp]; exact Ideal.add_mem _ (hf_cau (by omega)) (hy (m + j))
  have hyJ : y ∈ J := Ideal.mem_iInf.mpr fun N => by
    set j := N + 1
    obtain ⟨w, hw, hwx⟩ := (xseq j).2 N
    have hwy : w - y ∈ M ^ (m + j) := by
      have hwf : w - f j ∈ M ^ (m + j) := Ideal.Quotient.eq.mp (hwx.trans (hf_mk j).symm)
      have hsp : w - y = (w - f j) + (f j - y) := by ring
      rw [hsp]; exact Ideal.add_mem _ hwf (hy_better j)
    have hsub : y = w - (w - y) := by ring
    rw [hsub]
    exact Ideal.sub_mem _ hw (hpow N (Ideal.pow_le_pow_right (by omega) hwy))
  have hπy : π m y = xm := by
    have h0 : f 0 - y ∈ M ^ (m + 0) := hy_better 0
    have heq0 : π (m + 0) y = (xseq 0).1 :=
      (Ideal.Quotient.eq.mpr h0).symm.trans (hf_mk 0)
    exact heq0
  exact (Set.mem_iInter.mp hxm 0).2 ⟨y, hyJ, hπy⟩

lemma exists_min_artin_level (N : ℕ) :
    ∃ L : Ideal Sring, IsLocalRing.maximalIdeal Sring ^ (N + 1) ≤ L ∧
      HasArtinRep L ∧
      ∀ K : Ideal Sring, HasArtinRep K →
        L ≤ K ⊔ IsLocalRing.maximalIdeal Sring ^ (N + 1) := by
  classical
  set P := IsLocalRing.maximalIdeal Sring ^ (N + 1)
  have _ : Finite (Sring ⧸ P) := finite_sring_quot (N + 1)
  let _ : Fintype (Sring ⧸ P) := Fintype.ofFinite (Sring ⧸ P)
  let π : Sring →+* Sring ⧸ P := Ideal.Quotient.mk P
  let cardOf : Ideal Sring → ℕ := fun L => ((π '' (L : Set Sring)).toFinset).card
  have hex : ∃ c : ℕ, ∃ L : Ideal Sring, P ≤ L ∧ HasArtinRep L ∧ cardOf L = c :=
    ⟨cardOf (IsLocalRing.maximalIdeal Sring), IsLocalRing.maximalIdeal Sring,
      Ideal.pow_le_self (by omega), hasArtinRep_max, rfl⟩
  set cmin := Nat.find hex
  obtain ⟨L, hPL, hLrep, hLcard⟩ := Nat.find_spec hex
  refine ⟨L, hPL, hLrep, fun K hK => ?_⟩
  let L' : Ideal Sring := (L ⊓ K) ⊔ P
  have hPL' : P ≤ L' := le_sup_right
  have hL'L : L' ≤ L := sup_le inf_le_left hPL
  have hL'max : L' ≤ IsLocalRing.maximalIdeal Sring := hL'L.trans hLrep.2.1
  have hL'rep : HasArtinRep L' :=
    hasArtinRep_sup (hasArtinRep_inf hLrep hK) le_sup_left hL'max
  have hsub : (π '' (L' : Set Sring)).toFinset ⊆ (π '' (L : Set Sring)).toFinset := by
    intro q hq
    rw [Set.mem_toFinset] at hq ⊢
    obtain ⟨x, hx, rfl⟩ := hq
    exact ⟨x, hL'L hx, rfl⟩
  have hge : cmin ≤ cardOf L' := Nat.find_le ⟨L', hPL', hL'rep, rfl⟩
  have hcard_le : ((π '' (L : Set Sring)).toFinset).card ≤
      ((π '' (L' : Set Sring)).toFinset).card := hLcard.trans_le hge
  have heq_set : (π '' (L' : Set Sring)).toFinset = (π '' (L : Set Sring)).toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  intro x hx
  have hmem : π x ∈ (π '' (L' : Set Sring)).toFinset := by
    rw [heq_set, Set.mem_toFinset]; exact ⟨x, hx, rfl⟩
  rw [Set.mem_toFinset] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  have hdiff : x - y ∈ P := Ideal.Quotient.eq.mp hyx.symm
  have hsp : x = y + (x - y) := by ring
  have hL'_le : L' ≤ K ⊔ P := sup_le (inf_le_right.trans le_sup_left) le_sup_right
  have hp_le : P ≤ K ⊔ P := le_sup_right
  exact hsp ▸ Ideal.add_mem _ (hL'_le hy) (hp_le hdiff)

lemma hasArtinRep_univJ_sup (m : ℕ) (hm : 1 ≤ m) :
    HasArtinRep (univJ ⊔ IsLocalRing.maximalIdeal Sring ^ m) := by
  choose Lf hLf_pow hLf_rep hLf_min using exists_min_artin_level
  have hanti : Antitone Lf := by
    refine antitone_nat_of_succ_le fun N => ?_
    exact (hLf_min (N + 1) (Lf N) (hLf_rep N)).trans
      (sup_le le_rfl ((Ideal.pow_le_pow_right (by omega)).trans (hLf_pow N)))
  have hiInf : (⨅ N : ℕ, Lf N) = univJ := by
    refine le_antisymm (fun F hF A ρ hρ => ?_) (le_iInf fun N => (hLf_rep N).2.2.1)
    refine adic_mem_eq_zero (IsLocalRing.maximalIdeal A.Carrier) fun N => ?_
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      have hKrep := hasArtinRep_of_lift A ρ hρ (k + 1) (by omega)
      set K := RingHom.ker ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal A.Carrier ^ (k + 1))).comp
        (evalMvPS A (liftGenVec A ρ) (liftGenVec_mem A ρ hρ)))
      have hPK : IsLocalRing.maximalIdeal Sring ^ (k + 1) ≤ K := fun x hx => by
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact evalMvPS_map_max_pow A _ _ (k + 1) hx
      have hle : Lf k ≤ K := (hLf_min k K hKrep).trans (sup_le le_rfl hPK)
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hle (Ideal.mem_iInf.mp hF k))
  obtain ⟨N, hN⟩ := chevalley_lemma Lf hanti hLf_pow m
  rw [hiInf] at hN
  have heq : Lf N ⊔ (univJ ⊔ IsLocalRing.maximalIdeal Sring ^ m) =
      univJ ⊔ IsLocalRing.maximalIdeal Sring ^ m := sup_eq_right.mpr hN
  rw [← heq]
  exact hasArtinRep_sup (hLf_rep N) le_sup_left
    (sup_le (hLf_rep N).2.1 (sup_le univJ_le_max (Ideal.pow_le_self (by omega))))

/-- Construction and universality of `univRsq = Sring ⧸ univJ` and `univRhosq`. -/
abbrev RsqRing : Type := Sring ⧸ univJ

noncomputable def rsqRes : RsqRing →+* ZMod 3 :=
  Ideal.Quotient.lift univJ sringRes fun F hF => by
    rw [← RingHom.mem_ker, ker_sringRes]; exact univJ_le_max hF

instance isLocalRing_rsq : IsLocalRing RsqRing :=
  have _ : Nontrivial RsqRing :=
    ⟨⟨1, 0, fun h => one_ne_zero (by
      have hr := congr_arg rsqRes h
      rw [map_one, map_zero] at hr; exact hr)⟩⟩
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun q => by
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self F with h | h
    · exact Or.inl (h.map (Ideal.Quotient.mk univJ))
    · exact Or.inr (by simpa only [map_sub, map_one] using h.map (Ideal.Quotient.mk univJ))

lemma ker_rsqRes :
    RingHom.ker rsqRes = (IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk univJ) := by
  ext q
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨fun h => Ideal.mem_map_of_mem _ ?_, fun h => ?_⟩
  · change sringRes F = 0 at h
    rw [← ker_sringRes]; exact h
  · obtain ⟨m, hm, hmeq⟩ := (quot_mem_map_iff univJ _ _).mp h
    have hdiff : F - m ∈ univJ := Ideal.Quotient.eq.mp hmeq.symm
    have hFM : F ∈ IsLocalRing.maximalIdeal Sring := by
      have : F = m + (F - m) := by ring
      rw [this]; exact Ideal.add_mem _ hm (univJ_le_max hdiff)
    rw [← ker_sringRes] at hFM
    exact hFM

lemma rsq_max_eq :
    IsLocalRing.maximalIdeal RsqRing =
      (IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk univJ) := by
  have hsurj : Function.Surjective rsqRes := fun y =>
    ⟨Ideal.Quotient.mk univJ (y.val : Sring), by
      change sringRes (y.val : Sring) = y
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  rw [← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective rsqRes hsurj),
    ker_rsqRes]

instance isAdicComplete_rsq :
    IsAdicComplete (IsLocalRing.maximalIdeal RsqRing) RsqRing where
  prec' f hf := by
    let π : Sring →+* RsqRing := Ideal.Quotient.mk univJ
    have hsub : ∀ {m n : ℕ}, m ≤ n →
        f m - f n ∈ (IsLocalRing.maximalIdeal Sring ^ m).map π := fun {m n} hmn => by
      have hs := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, rsq_max_eq, ← Ideal.map_pow] at hs
      exact hs
    have hlift_step : ∀ n : ℕ, ∃ d ∈ IsLocalRing.maximalIdeal Sring ^ n,
        π d = f (n + 1) - f n := fun n => by
      obtain ⟨d, hd, hdeq⟩ := (quot_mem_map_iff univJ _ _).mp (hsub (Nat.le_succ n))
      exact ⟨-d, Submodule.neg_mem _ hd, by rw [map_neg, hdeq, neg_sub]⟩
    choose df hdf hdf_eq using hlift_step
    let g0 : Sring := Classical.choose (Ideal.Quotient.mk_surjective (f 0))
    have hg0 : π g0 = f 0 := Classical.choose_spec (Ideal.Quotient.mk_surjective (f 0))
    let g : ℕ → Sring := fun n => g0 + ∑ k ∈ Finset.range n, df k
    have hg_mk : ∀ n : ℕ, π (g n) = f n := fun n => by
      induction n with
      | zero => simpa [g] using hg0
      | succ n ih =>
        simp only [g, Finset.sum_range_succ, ← add_assoc, map_add]
        change π (g n) + π (df n) = f (n + 1)
        rw [ih, hdf_eq n, add_sub_cancel]
    have hg_cau : ∀ {m n : ℕ}, m ≤ n →
        g m - g n ∈ IsLocalRing.maximalIdeal Sring ^ m := fun {m n} hmn => by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
      clear hmn
      induction r with
      | zero => simp
      | succ r ihr =>
        have hstep : g (m + r) - g (m + (r + 1)) = -df (m + r) := by
          simp only [g, show m + (r + 1) = m + r + 1 by omega, Finset.sum_range_succ]; ring
        have hsp : g m - g (m + (r + 1)) =
            (g m - g (m + r)) + (g (m + r) - g (m + (r + 1))) := by ring
        rw [hsp, hstep]
        exact Ideal.add_mem _ ihr
          (Submodule.neg_mem _ (Ideal.pow_le_pow_right (by omega) (hdf (m + r))))
    obtain ⟨y, hy⟩ := adic_cauchy_limit g hg_cau
    refine ⟨π y, fun m => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, rsq_max_eq, ← Ideal.map_pow, ← hg_mk m,
      ← map_sub]
    exact Ideal.mem_map_of_mem π (hy m)

noncomputable def univRsq : CoeffAlg 3 (ZMod 3) where
  Carrier := RsqRing
  str := (Ideal.Quotient.mk univJ).comp (MvPowerSeries.C.comp (WittVector.equiv 3).toRingHom)
  str_isLocal := ⟨fun w hw => by
    have _ : IsLocalRing (WittVector 3 (ZMod 3)) := ringEquiv_isLocalRing (WittVector.equiv 3)
    by_contra hnw
    have hmw : w ∈ IsLocalRing.maximalIdeal (WittVector 3 (ZMod 3)) := by
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    let strS : WittVector 3 (ZMod 3) →+* Sring :=
      MvPowerSeries.C.comp (WittVector.equiv 3).toRingHom
    have hmem : strS w ∈ IsLocalRing.maximalIdeal Sring :=
      isLocalHom_map_max strS sringCoeffAlg.str_isLocal hmw
    have hmemQ : Ideal.Quotient.mk univJ (strS w) ∈ IsLocalRing.maximalIdeal RsqRing := by
      rw [rsq_max_eq]; exact Ideal.mem_map_of_mem _ hmem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmemQ
    exact hmemQ hw⟩
  res := rsqRes
  res_comp_str := by
    have _ : IsLocalRing (WittVector 3 (ZMod 3)) := ringEquiv_isLocalRing (WittVector.equiv 3)
    exact local_ringHom_zmod3_unique _ _
  ker_res := by rw [ker_rsqRes, rsq_max_eq]

noncomputable abbrev artinIdeal (n : ℕ) : Ideal Sring :=
  univJ ⊔ IsLocalRing.maximalIdeal Sring ^ (n + 1)

noncomputable def artinRho (n : ℕ) :
    G3 →* Matrix.GeneralLinearGroup (Fin 2) (Sring ⧸ artinIdeal n) :=
  Classical.choose (hasArtinRep_univJ_sup (n + 1) (by omega)).2.2.2

lemma artinRho_spec (n : ℕ) :
    IsOpen {g : G3 | artinRho n g = 1} ∧
    (∀ g : G3, artinRho n g ∈ unipGL2 (Sring ⧸ artinIdeal n)
      ((IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk (artinIdeal n)))) ∧
    (∀ (k : Fin numGens) (i j : Fin 2),
      (artinRho n (frattiniGen k)).1 i j = Ideal.Quotient.mk (artinIdeal n)
        ((1 : Matrix (Fin 2) (Fin 2) Sring) i j + MvPowerSeries.X (k, i, j))) :=
  Classical.choose_spec (hasArtinRep_univJ_sup (n + 1) (by omega)).2.2.2

lemma artinIdeal_anti {m n : ℕ} (hmn : m ≤ n) : artinIdeal n ≤ artinIdeal m :=
  sup_le le_sup_left ((Ideal.pow_le_pow_right (by omega)).trans le_sup_right)

lemma artinRho_compat {m n : ℕ} (hmn : m ≤ n) :
    (gl2_map_hom (Ideal.Quotient.factor (artinIdeal_anti hmn))).comp (artinRho n) =
      artinRho m := by
  let fac := Ideal.Quotient.factor (artinIdeal_anti hmn)
  let ρ' := (gl2_map_hom fac).comp (artinRho n)
  have ho' : IsOpen {g : G3 | ρ' g = 1} :=
    isOpen_of_one_nhds_sub ρ'.ker
      (Filter.mem_of_superset ((artinRho_spec n).1.mem_nhds (artinRho n).map_one) fun g hg => by
        change gl2_map_hom fac (artinRho n g) = 1; rw [hg, map_one])
  have hu' : ∀ g, ρ' g ∈ unipGL2 (Sring ⧸ artinIdeal m)
      ((IsLocalRing.maximalIdeal Sring).map (Ideal.Quotient.mk (artinIdeal m))) := fun g i j => by
    obtain ⟨x, hx, hxeq⟩ := (quot_mem_map_iff (artinIdeal n) _ _).mp ((artinRho_spec n).2.1 g i j)
    refine (quot_mem_map_iff (artinIdeal m) _ _).mpr ⟨x, hx, ?_⟩
    have hv : (ρ' g).1 i j = fac ((artinRho n g).1 i j) := rfl
    rw [hv, ← map_one_mat_apply fac i j, ← map_sub, ← hxeq]; rfl
  refine hasArtinRep_unique (le_sup_right : IsLocalRing.maximalIdeal Sring ^ (m + 1) ≤ artinIdeal m)
    ho' (artinRho_spec m).1 hu' (artinRho_spec m).2.1 fun k => ?_
  refine Units.ext (Matrix.ext fun i j => ?_)
  change fac ((artinRho n (frattiniGen k)).1 i j) = (artinRho m (frattiniGen k)).1 i j
  rw [(artinRho_spec n).2.2, (artinRho_spec m).2.2]; rfl

noncomputable def rsqToArtin (n : ℕ) : RsqRing →+* Sring ⧸ artinIdeal n :=
  Ideal.Quotient.factor (le_sup_left : univJ ≤ artinIdeal n)

lemma ker_rsqToArtin (n : ℕ) :
    RingHom.ker (rsqToArtin n) = IsLocalRing.maximalIdeal RsqRing ^ (n + 1) := by
  rw [rsq_max_eq, ← Ideal.map_pow]
  ext q
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmem : F ∈ artinIdeal n := Ideal.Quotient.eq_zero_iff_mem.mp h
    rw [artinIdeal, Submodule.mem_sup] at hmem
    obtain ⟨u, hu, v, hv, rfl⟩ := hmem
    have : Ideal.Quotient.mk univJ (u + v) = Ideal.Quotient.mk univJ v := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]
    rw [this]; exact Ideal.mem_map_of_mem _ hv
  · obtain ⟨v, hv, hveq⟩ := (quot_mem_map_iff univJ _ _).mp h
    have hdiff : F - v ∈ univJ := Ideal.Quotient.eq.mp hveq.symm
    have hF : F = (F - v) + v := by ring
    change Ideal.Quotient.mk (artinIdeal n) F = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hF]
    exact Submodule.add_mem_sup hdiff hv

lemma univRhosq_entry_exists (g : G3) (i j : Fin 2) :
    ∃ r : RsqRing, ∀ n : ℕ, rsqToArtin n r = (artinRho n g).1 i j := by
  let f : ℕ → RsqRing := fun n =>
    Classical.choose (Ideal.Quotient.factor_surjective le_sup_left ((artinRho n g).1 i j))
  have hf : ∀ n : ℕ, rsqToArtin n (f n) = (artinRho n g).1 i j := fun n =>
    Classical.choose_spec (Ideal.Quotient.factor_surjective le_sup_left ((artinRho n g).1 i j))
  have hcau : ∀ {m n : ℕ}, m ≤ n →
      f m - f n ∈ IsLocalRing.maximalIdeal RsqRing ^ m := fun {m n} hmn => by
    refine Ideal.pow_le_pow_right (Nat.le_succ m) ?_
    rw [← ker_rsqToArtin m, RingHom.mem_ker, map_sub, hf m]
    have hfac : rsqToArtin m (f n) =
        Ideal.Quotient.factor (artinIdeal_anti hmn) (rsqToArtin n (f n)) := by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f n)
      rw [← hx]; rfl
    have hcmp := congr_arg
      (fun ρ : G3 →* Matrix.GeneralLinearGroup (Fin 2) (Sring ⧸ artinIdeal m) => (ρ g).1 i j)
      (artinRho_compat hmn)
    rw [hfac, hf n]; change (artinRho m g).1 i j - _ = 0
    rw [← hcmp]; exact sub_self _
  obtain ⟨r, hr⟩ := adic_cauchy_limit f hcau
  refine ⟨r, fun n => ?_⟩
  have hsub : f (n + 1) - r ∈ RingHom.ker (rsqToArtin n) := by
    rw [ker_rsqToArtin n]; exact hr (n + 1)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
  rw [← hsub]
  have hfac : rsqToArtin n (f (n + 1)) =
      Ideal.Quotient.factor (artinIdeal_anti (Nat.le_succ n)) (rsqToArtin (n + 1) (f (n + 1))) := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f (n + 1))
    rw [← hx]; rfl
  rw [hfac, hf (n + 1)]
  exact congr_arg
    (fun ρ : G3 →* Matrix.GeneralLinearGroup (Fin 2) (Sring ⧸ artinIdeal n) => (ρ g).1 i j)
    (artinRho_compat (Nat.le_succ n))

lemma rsq_eq_of_artin_eq {x y : RsqRing} (h : ∀ n : ℕ, rsqToArtin n x = rsqToArtin n y) :
    x = y :=
  sub_eq_zero.mp (adic_mem_eq_zero (IsLocalRing.maximalIdeal RsqRing) fun n => by
    refine Ideal.pow_le_pow_right (Nat.le_succ n) ?_
    rw [← ker_rsqToArtin n, RingHom.mem_ker, map_sub, h n, sub_self])

noncomputable def univMat (g : G3) : Matrix (Fin 2) (Fin 2) RsqRing :=
  fun i j => Classical.choose (univRhosq_entry_exists g i j)

lemma univMat_mod (g : G3) (i j : Fin 2) (n : ℕ) :
    rsqToArtin n (univMat g i j) = (artinRho n g).1 i j :=
  Classical.choose_spec (univRhosq_entry_exists g i j) n

lemma univMat_one : univMat 1 = 1 :=
  Matrix.ext fun i j => rsq_eq_of_artin_eq fun n => by
    rw [univMat_mod, (artinRho n).map_one]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]

lemma univMat_mul (g₁ g₂ : G3) : univMat (g₁ * g₂) = univMat g₁ * univMat g₂ :=
  Matrix.ext fun i j => rsq_eq_of_artin_eq fun n => by
    rw [univMat_mod, Matrix.mul_apply, map_sum]
    simp only [map_mul, univMat_mod]
    rw [← Matrix.mul_apply]; rfl

noncomputable def univRhosq : G3 →* Matrix.GeneralLinearGroup (Fin 2) univRsq.Carrier where
  toFun g := {
    val := univMat g
    inv := univMat g⁻¹
    val_inv := (univMat_mul g g⁻¹).symm.trans
      ((congr_arg univMat (mul_inv_cancel g)).trans univMat_one)
    inv_val := (univMat_mul g⁻¹ g).symm.trans
      ((congr_arg univMat (inv_mul_cancel g)).trans univMat_one) }
  map_one' := Units.ext univMat_one
  map_mul' g₁ g₂ := Units.ext (univMat_mul g₁ g₂)

lemma univRhosq_gen (k : Fin numGens) (i j : Fin 2) :
    (univRhosq (frattiniGen k)).1 i j = Ideal.Quotient.mk univJ
      ((1 : Matrix (Fin 2) (Fin 2) Sring) i j + MvPowerSeries.X (k, i, j)) :=
  rsq_eq_of_artin_eq fun n => by
    change rsqToArtin n (univMat (frattiniGen k) i j) = _
    rw [univMat_mod, (artinRho_spec n).2.2]; rfl

lemma isFramedLift_univRhosq :
    IsFramedLift 3 (⊥ : IntermediateField ℚ_[3] AlgCl3) (ZMod 3) 1 univRsq univRhosq := by
  refine ⟨fun i j g₀ n => ?_, fun g i j => ?_⟩
  · have hopen := (artinRho_spec n).1
    have hcont : Continuous (fun g : G3 => g₀⁻¹ * g) := continuous_const.mul continuous_id
    have hU : (fun g : G3 => g₀⁻¹ * g) ⁻¹' {u : G3 | artinRho n u = 1} ∈ nhds g₀ :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hopen.mem_nhds (artinRho n).map_one)
    refine ⟨_, hU, fun g hg => Ideal.pow_le_pow_right (Nat.le_succ n) ?_⟩
    change artinRho n (g₀⁻¹ * g) = 1 at hg
    have heq : artinRho n g = artinRho n g₀ := by
      have := congr_arg (artinRho n g₀ * ·) hg
      rw [← map_mul, mul_inv_cancel_left, mul_one] at this; exact this
    change univMat g i j - univMat g₀ i j ∈ IsLocalRing.maximalIdeal RsqRing ^ (n + 1)
    rw [← ker_rsqToArtin n, RingHom.mem_ker, map_sub, univMat_mod, univMat_mod, heq, sub_self]
  · have hmem : univMat g i j - (1 : Matrix (Fin 2) (Fin 2) RsqRing) i j ∈
        IsLocalRing.maximalIdeal RsqRing := by
      obtain ⟨m, hm, hmeq⟩ := (quot_mem_map_iff (artinIdeal 0) _ _).mp
        ((artinRho_spec 0).2.1 g i j)
      have hmod : rsqToArtin 0
          (univMat g i j - (1 : Matrix (Fin 2) (Fin 2) RsqRing) i j -
            Ideal.Quotient.mk univJ m) = 0 := by
        rw [map_sub, map_sub, univMat_mod]
        have h1 : rsqToArtin 0 ((1 : Matrix (Fin 2) (Fin 2) RsqRing) i j) =
            (1 : Matrix (Fin 2) (Fin 2) (Sring ⧸ artinIdeal 0)) i j := by
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.one_apply_ne hij]
        rw [h1, ← hmeq]; exact sub_self _
      rw [← RingHom.mem_ker, ker_rsqToArtin 0, pow_one] at hmod
      have hsp : univMat g i j - (1 : Matrix (Fin 2) (Fin 2) RsqRing) i j =
          Ideal.Quotient.mk univJ m +
            (univMat g i j - (1 : Matrix (Fin 2) (Fin 2) RsqRing) i j -
              Ideal.Quotient.mk univJ m) := by ring
      rw [hsp]
      refine Ideal.add_mem _ ?_ hmod
      rw [rsq_max_eq]; exact Ideal.mem_map_of_mem _ hm
    have hr0 : rsqRes (univMat g i j - (1 : Matrix (Fin 2) (Fin 2) RsqRing) i j) = 0 := by
      have : univMat g i j - (1 : Matrix (Fin 2) (Fin 2) RsqRing) i j ∈ RingHom.ker rsqRes := by
        rw [ker_rsqRes, ← rsq_max_eq]; exact hmem
      exact this
    rw [map_sub, sub_eq_zero] at hr0
    change rsqRes (univMat g i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j
    rw [hr0]; exact map_one_mat_apply rsqRes i j

lemma isUniversal_univRsq :
    IsUniversalFramedDeformationRing 3 (⊥ : IntermediateField ℚ_[3] AlgCl3) (ZMod 3) 1
      univRsq univRhosq := by
  refine ⟨isFramedLift_univRhosq, fun A ρ hρ => ?_⟩
  set φS : Sring →+* A.Carrier := evalMvPS A (liftGenVec A ρ) (liftGenVec_mem A ρ hρ)
  let φR : RsqRing →+* A.Carrier := Ideal.Quotient.lift univJ φS fun F hF => hF A ρ hρ
  have hres_comp : A.res.comp φR = univRsq.res := by
    refine RingHom.ext fun q => ?_
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact evalMvPS_res A (liftGenVec A ρ) (liftGenVec_mem A ρ hρ) F
  have hφ_local : IsLocalHom φR := ⟨fun q hq => by
    by_contra hnq
    have hmem : q ∈ IsLocalRing.maximalIdeal RsqRing := by
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hres0 : rsqRes q = 0 := by
      have : q ∈ RingHom.ker rsqRes := by rw [ker_rsqRes, ← rsq_max_eq]; exact hmem
      exact this
    have hA0 : A.res (φR q) = 0 := by
      change (A.res.comp φR) q = 0; rw [hres_comp]; exact hres0
    have hAmem : φR q ∈ IsLocalRing.maximalIdeal A.Carrier := by
      rw [← A.ker_res]; exact hA0
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hAmem
    exact hAmem hq⟩
  have hcomp_str : φR.comp univRsq.str = A.str := by
    ext w
    change φS (MvPowerSeries.C ((WittVector.equiv 3) w)) = A.str w
    rw [evalMvPS_C]
    simp [coeffAlgZ3]
  let φ : CoeffHom univRsq A := {
    hom := φR
    isLocal := hφ_local
    comp_str := hcomp_str
    res_comp := hres_comp }
  have hpush : ∀ (g : G3) (i j : Fin 2), φ.hom ((univRhosq g).1 i j) = (ρ g).1 i j := by
    intro g i j
    refine sub_eq_zero.mp (adic_mem_eq_zero (IsLocalRing.maximalIdeal A.Carrier) fun N => ?_)
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      set MA := IsLocalRing.maximalIdeal A.Carrier
      let πA : A.Carrier →+* A.Carrier ⧸ MA ^ (n + 1) := Ideal.Quotient.mk (MA ^ (n + 1))
      let barφ : Sring ⧸ artinIdeal n →+* A.Carrier ⧸ MA ^ (n + 1) :=
        Ideal.Quotient.lift (artinIdeal n) (πA.comp φS) fun F hF => by
          rw [artinIdeal, Submodule.mem_sup] at hF
          obtain ⟨u, hu, v, hv, rfl⟩ := hF
          rw [map_add, RingHom.comp_apply, hu A ρ hρ, map_zero, zero_add,
            RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact evalMvPS_map_max_pow A _ _ (n + 1) hv
      have hcomm_mat : ∀ g' i' j',
          πA (φR (univMat g' i' j')) = barφ ((artinRho n g').1 i' j') := fun g' i' j' => by
        rw [← univMat_mod g' i' j' n]
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (univMat g' i' j')
        rw [← hx]; rfl
      let ρ1 : G3 →* Matrix.GeneralLinearGroup (Fin 2) (A.Carrier ⧸ MA ^ (n + 1)) :=
        (gl2_map_hom barφ).comp (artinRho n)
      let ρ2 : G3 →* Matrix.GeneralLinearGroup (Fin 2) (A.Carrier ⧸ MA ^ (n + 1)) :=
        (gl2_map_hom πA).comp ρ
      have _ : Finite (A.Carrier ⧸ MA ^ (n + 1)) := finite_coeffAlg_quot A (n + 1)
      set MQ : Ideal (A.Carrier ⧸ MA ^ (n + 1)) := MA.map πA
      have h3Q : (3 : A.Carrier ⧸ MA ^ (n + 1)) ∈ MQ :=
        (quot_mem_map_iff (MA ^ (n + 1)) MA _).mpr ⟨3, coeffAlg_three_mem_max A, map_ofNat πA 3⟩
      have hMQnilp : MQ ^ (n + 1) = ⊥ := by
        rw [← Ideal.map_pow, eq_bot_iff]
        intro q hq
        obtain ⟨x, hx, rfl⟩ := (quot_mem_map_iff (MA ^ (n + 1)) _ q).mp hq
        exact (Submodule.mem_bot _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
      let U := unipGL2 (A.Carrier ⧸ MA ^ (n + 1)) MQ
      have hPU : IsPGroup 3 U := unipGL2_isPGroup h3Q hMQnilp
      have hpow3 : ∀ {x : U} {k : ℕ}, x ^ (3 ^ k) = 1 → ∀ c : ℕ, x ^ (3 ^ (k + c)) = 1 :=
        fun {x k} hx c => by
          have hp : 3 ^ (k + c) = 3 ^ k * 3 ^ c := Nat.pow_add 3 k c
          calc x ^ (3 ^ (k + c)) = x ^ (3 ^ k * 3 ^ c) := congr_arg (fun e => x ^ e) hp
            _ = (x ^ (3 ^ k)) ^ (3 ^ c) := pow_mul x (3 ^ k) (3 ^ c)
            _ = 1 ^ (3 ^ c) := congr_arg (fun y => y ^ (3 ^ c)) hx
            _ = 1 := one_pow (3 ^ c)
      have hPprod : IsPGroup 3 (U × U) := fun p => by
        obtain ⟨a, ha⟩ := hPU p.1; obtain ⟨b, hb⟩ := hPU p.2
        have h1 : max a b = a + (max a b - a) := by omega
        have h2 : max a b = b + (max a b - b) := by omega
        exact ⟨max a b, Prod.ext
          ((congr_arg (fun e => p.1 ^ (3 ^ e)) h1).trans (hpow3 ha (max a b - a)))
          ((congr_arg (fun e => p.2 ^ (3 ^ e)) h2).trans (hpow3 hb (max a b - b)))⟩
      have hu1 : ∀ g', ρ1 g' ∈ U := fun g' a b => by
        obtain ⟨m, hm, hmeq⟩ := (quot_mem_map_iff (artinIdeal n) _ _).mp
          ((artinRho_spec n).2.1 g' a b)
        have hv : (ρ1 g').1 a b = barφ ((artinRho n g').1 a b) := rfl
        rw [hv, ← map_one_mat_apply barφ a b, ← map_sub, ← hmeq]
        exact Ideal.mem_map_of_mem πA (evalMvPS_map_max A _ _ hm)
      have hu2 : ∀ g', ρ2 g' ∈ U := fun g' a b => by
        have hv : (ρ2 g').1 a b = πA ((ρ g').1 a b) := rfl
        rw [hv, ← map_one_mat_apply πA a b, ← map_sub]
        refine Ideal.mem_map_of_mem πA ?_
        have hkerMA : MA = RingHom.ker A.res := A.ker_res.symm
        rw [hkerMA, RingHom.mem_ker, map_sub, hρ.2, map_one_mat_apply]; exact sub_self _
      let fprod : G3 →* U × U := {
        toFun := fun g' => (⟨ρ1 g', hu1 g'⟩, ⟨ρ2 g', hu2 g'⟩)
        map_one' := by ext <;> simp
        map_mul' := fun a b => by ext <;> simp }
      have hf_open : IsOpen {g' : G3 | fprod g' = 1} := by
        choose Uf hUf hUmem using fun p : Fin 2 × Fin 2 => hρ.1 p.1 p.2 1 (n + 1)
        have h1n : {g' : G3 | artinRho n g' = 1} ∩ (⋂ p, Uf p) ∈ nhds (1 : G3) :=
          Filter.inter_mem ((artinRho_spec n).1.mem_nhds (artinRho n).map_one)
            (Filter.iInter_mem.mpr hUf)
        refine isOpen_of_one_nhds_sub fprod.ker (Filter.mem_of_superset h1n fun g' ⟨hg1, hg2⟩ => ?_)
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change gl2_map_hom barφ (artinRho n g') = 1; rw [hg1, map_one]
        · ext a b
          have hm := hUmem (a, b) g' (Set.mem_iInter.mp hg2 (a, b))
          rw [ρ.map_one] at hm
          change πA ((ρ g').1 a b) = (1 : Matrix (Fin 2) (Fin 2) (A.Carrier ⧸ MA ^ (n + 1))) a b
          rw [Ideal.Quotient.eq.mpr hm]
          by_cases hab : a = b
          · subst hab; simp
          · simp [Matrix.one_apply_ne hab]
      have hdiag : ρ1 g = ρ2 g :=
        Submonoid.closure_induction (motive := fun p _ => p.1.1 = p.2.1)
          (fun p hp => by
            obtain ⟨k, rfl⟩ := hp
            ext a b
            change barφ ((artinRho n (frattiniGen k)).1 a b) = πA ((ρ (frattiniGen k)).1 a b)
            rw [(artinRho_spec n).2.2]
            change πA (φS ((1 : Matrix (Fin 2) (Fin 2) Sring) a b + MvPowerSeries.X (k, a, b))) = _
            rw [map_add, evalMvPS_X]
            have h1 : φS ((1 : Matrix (Fin 2) (Fin 2) Sring) a b) =
                (1 : Matrix (Fin 2) (Fin 2) A.Carrier) a b := by
              by_cases hab : a = b
              · subst hab; simp
              · simp [Matrix.one_apply_ne hab]
            rw [h1]; simp [liftGenVec])
          rfl (fun _ _ _ _ h1 h2 => by change _ * _ = _ * _; rw [h1, h2])
          (frattini_submonoid_generates hPprod fprod hf_open g)
      refine Ideal.Quotient.eq.mp ?_
      change πA (φR (univMat g i j)) = πA ((ρ g).1 i j)
      rw [hcomm_mat]
      exact congr_arg
        (fun u : Matrix.GeneralLinearGroup (Fin 2) (A.Carrier ⧸ MA ^ (n + 1)) => u.1 i j) hdiag
  refine ⟨φ, hpush, fun ψ hψ => ?_⟩
  have hhom_eq : ψ.hom = φ.hom := by
    let ψS : Sring →+* A.Carrier := ψ.hom.comp (Ideal.Quotient.mk univJ)
    have hψS_loc : IsLocalHom ψS := ⟨fun F hF => by
      have hq : IsUnit (Ideal.Quotient.mk univJ F) := ψ.isLocal.map_nonunit _ hF
      by_contra hnF
      have hmF : F ∈ IsLocalRing.maximalIdeal Sring := by
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      have hm : Ideal.Quotient.mk univJ F ∈ IsLocalRing.maximalIdeal RsqRing := by
        rw [rsq_max_eq]; exact Ideal.mem_map_of_mem _ hmF
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
      exact hm hq⟩
    have hψS_eq : ψS = φS := evalMvPS_unique A (liftGenVec A ρ) (liftGenVec_mem A ρ hρ)
      ψS hψS_loc ψ.comp_str fun idx => by
        have hgen := congr_arg ψ.hom (univRhosq_gen idx.1 idx.2.1 idx.2.2)
        have h1 : ψS ((1 : Matrix (Fin 2) (Fin 2) Sring) idx.2.1 idx.2.2) =
            (1 : Matrix (Fin 2) (Fin 2) A.Carrier) idx.2.1 idx.2.2 :=
          map_one_mat_apply ψS idx.2.1 idx.2.2
        have hgen' : (ρ (frattiniGen idx.1)).1 idx.2.1 idx.2.2 =
            ψS ((1 : Matrix (Fin 2) (Fin 2) Sring) idx.2.1 idx.2.2) +
              ψS (MvPowerSeries.X idx) := by
          rw [← hψ, hgen]
          exact map_add ψS ((1 : Matrix (Fin 2) (Fin 2) Sring) idx.2.1 idx.2.2)
            (MvPowerSeries.X idx)
        rw [h1] at hgen'
        rw [liftGenVec, hgen', add_sub_cancel_left]
    exact RingHom.ext fun q => by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact congr_arg (fun f : Sring →+* A.Carrier => f F) hψS_eq
  rcases ψ with ⟨ψh, _, _, _⟩
  change ψh = φR at hhom_eq
  subst hhom_eq; rfl

lemma isIntegralLocalPoint_comp {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] {E : IntermediateField ℚ_[3] AlgCl3}
    {x : S →+* E} (hx : IsIntegralLocalPoint 3 E x)
    (φ : R →+* S) (hφ : IsLocalHom φ) :
    IsIntegralLocalPoint 3 E (x.comp φ) :=
  ⟨fun r => hx.1 (φ r),
    fun r hr => hx.2 (φ r) (isLocalHom_map_max φ hφ hr)⟩

end MO380625Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380625.main) := by
  intro hmain
  have hcont_triv : OMA.S_mo_380625.IsContinuousModRep 3
      (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) (ZMod 3) 1 :=
    fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ => rfl⟩
  obtain ⟨I, _, hI⟩ := hmain 3 (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) (ZMod 3) 1
    hcont_triv 0 MO380625Proof.univRsq MO380625Proof.univRhosq MO380625Proof.isUniversal_univRsq
  obtain ⟨φ, hφ_push, _⟩ := MO380625Proof.isUniversal_univRsq.2
    MO380625Proof.psCoeffAlg MO380625Proof.rhoT MO380625Proof.isFramedLift_rhoT
  have hI_ker_φ : I ≤ RingHom.ker φ.hom := by
    intro r hr
    rw [RingHom.mem_ker]
    refine MO380625Proof.powerSeries_eq_zero_of_eval_pi3_zero fun n => ?_
    let evn := MO380625Proof.evalPS (MO380625Proof.Kcyc (n + 1))
      ⟨MO380625Proof.pi3 n, MO380625Proof.pi3_mem_Kcyc_succ n⟩
      (MO380625Proof.norm_pi3_elem_lt_one n)
    let xn := evn.comp φ.hom
    have hxn_pt : OMA.S_mo_380625.IsIntegralLocalPoint 3 (MO380625Proof.Kcyc (n + 1)) xn :=
      MO380625Proof.isIntegralLocalPoint_comp
        (MO380625Proof.isIntegralLocalPoint_evalPS _ _ _) φ.hom φ.isLocal
    have hpush_n : (Matrix.GeneralLinearGroup.map xn).comp
        MO380625Proof.univRhosq = MO380625Proof.rhoFin n :=
      MonoidHom.ext fun g => Units.ext (Matrix.ext fun i j => by
        change evn (φ.hom ((MO380625Proof.univRhosq g).1 i j)) = (MO380625Proof.rhoFin n g).1 i j
        rw [hφ_push, MO380625Proof.evalPS_pi3_rhoT])
    have hght_n : OMA.S_mo_380625.HasEqualGeneralizedHTWeights 3
        (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) (MO380625Proof.Kcyc (n + 1))
        ((Matrix.GeneralLinearGroup.map xn).comp MO380625Proof.univRhosq) 0 := by
      rw [hpush_n]; exact MO380625Proof.hasGHT_rhoFin n
    exact (hI (MO380625Proof.Kcyc (n + 1)) inferInstance xn hxn_pt).mpr hght_n hr
  let ev3 := MO380625Proof.evalPS (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3))
    MO380625Proof.threeBot MO380625Proof.norm_three_bot_lt_one
  let x3 := ev3.comp φ.hom
  have hx3_pt : OMA.S_mo_380625.IsIntegralLocalPoint 3
      (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) x3 :=
    MO380625Proof.isIntegralLocalPoint_comp
      (MO380625Proof.isIntegralLocalPoint_evalPS _ _ _) φ.hom φ.isLocal
  have hI_ker_x3 : I ≤ RingHom.ker x3 := fun r hr =>
    (congr_arg ev3 (hI_ker_φ hr)).trans ev3.map_zero
  have hght_3 :=
    (hI (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) inferInstance x3 hx3_pt).mp hI_ker_x3
  have hpush_3 : (Matrix.GeneralLinearGroup.map x3).comp
      MO380625Proof.univRhosq = MO380625Proof.rho3 :=
    MonoidHom.ext fun g => Units.ext (Matrix.ext fun i j => by
      change ev3 (φ.hom ((MO380625Proof.univRhosq g).1 i j)) = (MO380625Proof.rho3 g).1 i j
      rw [hφ_push, MO380625Proof.evalPS_three_rhoT])
  rw [hpush_3] at hght_3
  exact MO380625Proof.not_hasGHT_rho3 hght_3
