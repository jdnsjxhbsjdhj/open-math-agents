import OMAStatements.S_mo_337678
import Mathlib

open CategoryTheory OMA.S_mo_337678 Polynomial

namespace Aux337678

universe v u w

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]

lemma map_pow' (H : B ⥤ ModuleCat.{w} k) [H.Additive] [H.Linear k] {W : B} (t : End W) (n : ℕ) :
    (H.map (t ^ n : End W)).hom = (H.map t).hom ^ n := by
  induction n with
  | zero => 
    rw [pow_zero, pow_zero, End.one_def, H.map_id]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_def, H.map_comp, ModuleCat.hom_comp, ih]
    rfl

lemma map_aeval (H : B ⥤ ModuleCat.{w} k) [H.Additive] [H.Linear k] {W : B} (t : End W) (p : k[X]) :
    (H.map (aeval t p : End W)).hom = aeval (H.map t).hom p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => 
    rw [map_add, map_add, ← hp, ← hq]
    have := H.map_add (f := (aeval t p : End W)) (g := (aeval t q : End W))
    exact congrArg ModuleCat.Hom.hom this
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, ← map_pow']
    exact congrArg ModuleCat.Hom.hom (H.map_smul a (t ^ n : End W))

lemma range_eq {U : Type w} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (T : Module.End k U) (mu : k) (m : ℕ) (Q a b : k[X]) (hQ : ¬ (X - C mu) ∣ Q)
    (hab : a * (X - C mu) ^ m + b * Q = 1) (hP : aeval T ((X - C mu) ^ m * Q) = 0) :
    LinearMap.range (aeval T (b * Q)) = T.maxGenEigenspace mu := by
  have hX : ∀ n : ℕ, aeval T ((X - C mu) ^ n) = (T - algebraMap k (Module.End k U) mu) ^ n := by
    intro n; simp
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨m, ?_⟩
    have h : aeval T ((X - C mu) ^ m) * aeval T (b * Q) = 0 := by
      rw [← map_mul, show (X - C mu) ^ m * (b * Q) = b * ((X - C mu) ^ m * Q) by ring, map_mul, hP,
        mul_zero]
    have h' := LinearMap.congr_fun h v
    rw [hX] at h'
    exact h'
  · intro v hv
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨n, hn⟩ := hv
    have hn' : aeval T ((X - C mu) ^ n) v = 0 := by rw [hX]; exact hn
    have hco : IsCoprime ((X - C mu) ^ n) Q :=
      IsCoprime.pow_left (((irreducible_X_sub_C mu).coprime_iff_not_dvd).2 hQ)
    obtain ⟨c, d, hcd⟩ := hco
    have h1 : aeval T (b * Q) v = v := by
      have e1 : (1 : k[X]) - b * Q = (a * (X - C mu) ^ m) * (c * (X - C mu) ^ n + d * Q) := by
        rw [hcd, mul_one, ← hab]; ring
      have e2 : (1 : k[X]) - b * Q = (a * (X - C mu) ^ m * c) * (X - C mu) ^ n +
          (a * d) * ((X - C mu) ^ m * Q) := by rw [e1]; ring
      have e3 : aeval T ((1 : k[X]) - b * Q) v = 0 := by
        rw [e2, map_add, map_mul, map_mul (aeval T) (a * d), hP, mul_zero, add_zero, Module.End.mul_apply,
          hn', map_zero]
      rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at e3
      exact e3.symm
    exact ⟨v, h1⟩

lemma finrank_split (H : B ⥤ ModuleCat.{w} k) [∀ W, FiniteDimensional k (H.obj W)] {W Y : B}
    (i : Y ⟶ W) (p : W ⟶ Y) (h : i ≫ p = 𝟙 Y) :
    Module.finrank k (LinearMap.range (H.map (p ≫ i)).hom) = Module.finrank k (H.obj Y) := by
  have h1 : (H.map p).hom ∘ₗ (H.map i).hom = LinearMap.id := by
    rw [← ModuleCat.hom_comp, ← H.map_comp, h, H.map_id]; rfl
  have hs : Function.Surjective (H.map p).hom := fun y => ⟨(H.map i).hom y, LinearMap.congr_fun h1 y⟩
  have hi : Function.Injective (H.map i).hom :=
    Function.LeftInverse.injective (g := (H.map p).hom) (fun y => LinearMap.congr_fun h1 y)
  rw [H.map_comp, ModuleCat.hom_comp, LinearMap.range_comp, LinearMap.range_eq_top.2 hs, Submodule.map_top]
  exact LinearMap.finrank_range_of_inj hi

variable [IsAlgClosed k] [IsIdempotentComplete B]

theorem det_formula (omega H0 H1 : B ⥤ ModuleCat.{w} k)
    [omega.Additive] [H0.Additive] [H1.Additive]
    [omega.Linear k] [H0.Linear k] [H1.Linear k] [omega.Faithful]
    [∀ W, FiniteDimensional k (omega.obj W)] [∀ W, FiniteDimensional k (H0.obj W)]
    [∀ W, FiniteDimensional k (H1.obj W)] (g : ℕ) (hg : 1 ≤ g)
    (RR : ∀ W, (Module.finrank k (H0.obj W) : ℤ) - Module.finrank k (H1.obj W) =
      (1 - (g : ℤ)) * Module.finrank k (omega.obj W)) (W : B) (t : W ⟶ W) :
    LinearMap.det (H1.map t).hom =
      LinearMap.det (H0.map t).hom * LinearMap.det (omega.map t).hom ^ (g - 1) := by
  classical
  let s : End W := t
  set P : k[X] := LinearMap.charpoly (omega.map t).hom with hPdef
  have hP0 : P ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  have hPs : (aeval s P : End W) = 0 := by
    apply omega.map_injective
    apply ModuleCat.hom_ext
    rw [map_aeval, omega.map_zero]
    exact LinearMap.aeval_self_charpoly _
  have key : ∀ mu : k, (Module.finrank k (Module.End.maxGenEigenspace (H0.map t).hom mu) : ℤ) -
      Module.finrank k (Module.End.maxGenEigenspace (H1.map t).hom mu) =
      (1 - (g : ℤ)) * Module.finrank k (Module.End.maxGenEigenspace (omega.map t).hom mu) := by
    intro mu
    obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 mu
    set m := P.rootMultiplicity mu
    have hco : IsCoprime ((X - C mu) ^ m) Q :=
      IsCoprime.pow_left (((irreducible_X_sub_C mu).coprime_iff_not_dvd).2 hQ)
    obtain ⟨a, b, hab⟩ := hco
    have hid : (aeval s (b * Q) : End W) * aeval s (b * Q) = aeval s (b * Q) := by
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      have : b * Q * (b * Q) - b * Q = -(a * b) * P := by
        rw [hPQ]
        linear_combination (b * Q) * hab
      rw [this, map_mul, hPs, mul_zero]
    obtain ⟨Y, i, p, h1, h2⟩ := IsIdempotentComplete.idempotents_split W (aeval s (b * Q) : End W) hid
    have r : ∀ (H : B ⥤ ModuleCat.{w} k) [H.Additive] [H.Linear k]
        [∀ W, FiniteDimensional k (H.obj W)],
        Module.finrank k (Module.End.maxGenEigenspace (H.map t).hom mu) = Module.finrank k (H.obj Y) := by
      intro H _ _ _
      rw [← finrank_split H i p h1, h2, map_aeval, range_eq (H.map s).hom mu m Q a b hQ hab]
      rw [← hPQ, ← map_aeval, hPs, H.map_zero]; rfl
    rw [r H0, r H1, r omega]
    exact RR Y
  have roots : (H1.map t).hom.charpoly.roots =
      (H0.map t).hom.charpoly.roots + (g - 1) • (omega.map t).hom.charpoly.roots := by
    ext mu
    rw [Multiset.count_add, Multiset.count_nsmul, count_roots, count_roots, count_roots,
      ← LinearMap.finrank_maxGenEigenspace_eq, ← LinearMap.finrank_maxGenEigenspace_eq,
      ← LinearMap.finrank_maxGenEigenspace_eq]
    have := key mu
    zify [hg]
    linarith
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
    Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
    Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), roots, Multiset.prod_add,
    Multiset.prod_nsmul]

lemma det_perfect {G : Type} [Group G] (hG : commutator G = ⊤) {V : Type w} [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (x : G) : LinearMap.det (rho x) = 1 := by
  let f : G →* kˣ := (Units.map (LinearMap.det : (V →ₗ[k] V) →* k)).comp rho.toHomUnits
  have hf : f.ker = ⊤ := top_le_iff.1 (hG ▸ Abelianization.commutator_subset_ker f)
  have : f x = 1 := by rw [← MonoidHom.mem_ker, hf]; trivial
  exact congrArg Units.val this

end Aux337678

open Aux337678 in
theorem OMA.solution : type_of% @OMA.S_mo_337678.main := by
  intro k _ _ B _ _ _ _ omega H0 H1 _ _ _ _ _ _ _ _ _ _ g hg RR
  have D := det_formula omega H0 H1 g hg RR
  refine ⟨D, ?_, ?_⟩
  · intro G _ hG V _ _ rho A _ ev W act theta hth a
    have h1 : LinearMap.det (omega.map (act a).hom).hom = 1 := by
      rw [← det_perfect hG rho (ev a), ← LinearMap.det_conj (omega.map (act a).hom).hom theta]
      congr 1
      ext x
      simp [hth]
    have h0 : LinearMap.det (H0.map (act a).hom).hom ≠ 0 := by
      have : LinearMap.det (H0.map (act a).inv).hom * LinearMap.det (H0.map (act a).hom).hom = 1 := by
        rw [← LinearMap.det_comp, ← ModuleCat.hom_comp, ← H0.map_comp]
        rw [show (act a).hom ≫ (act a).inv = 𝟙 W from (act a).hom_inv_id, H0.map_id]
        exact LinearMap.det_id
      exact right_ne_zero_of_mul_eq_one this
    rw [thetaCharacter, D, h1, one_pow, mul_one, inv_mul_cancel₀ h0]
  · intro W c hc
    have hs : ∀ (H : B ⥤ ModuleCat k) [H.Additive] [H.Linear k],
        LinearMap.det (H.map (c • 𝟙 W)).hom = c ^ Module.finrank k (H.obj W) := by
      intro H _ _
      rw [H.map_smul, H.map_id, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.det_smul,
        LinearMap.det_id, mul_one]
    rw [thetaCharacter, D, hs H0, hs omega, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul,
      ← pow_mul, mul_comm]
