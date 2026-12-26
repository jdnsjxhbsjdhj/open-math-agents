import OMAStatements.S_mo_27717
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_27717 Matrix

lemma gen0 {R : Type} [CommRing R] (q : Rˣ) :
    heckeGen q 0 = !![(q : R), -((q⁻¹ : Rˣ) : R); 0, -((q⁻¹ : Rˣ) : R)] := rfl

lemma gen1 {R : Type} [CommRing R] (q : Rˣ) :
    heckeGen q 1 = !![-((q⁻¹ : Rˣ) : R), 0; -(q : R), (q : R)] := rfl

lemma det_gen {R : Type} [CommRing R] (q : Rˣ) (i : Fin 2) : (heckeGen q i).det = -1 := by
  fin_cases i
  · simp [gen0, Matrix.det_fin_two]
  · simp [gen1, Matrix.det_fin_two]

noncomputable def G {R : Type} [CommRing R] (q : Rˣ) (i : Fin 2) : GL (Fin 2) R :=
  Matrix.GeneralLinearGroup.mk'' (heckeGen q i) (by rw [det_gen]; exact isUnit_one.neg)

lemma G_val {R : Type} [CommRing R] (q : Rˣ) (i : Fin 2) : (G q i).val = heckeGen q i := rfl

lemma prod01 {R : Type} [CommRing R] (q : Rˣ) :
    heckeGen q 0 * heckeGen q 1 = !![(0 : R), -1; 1, -1] := by
  rw [gen0, gen1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma braid {R : Type} [CommRing R] (q : Rˣ) :
    G q 0 * G q 1 * G q 0 = G q 1 * G q 0 * G q 1 := by
  apply Units.ext
  rw [mul_assoc (G q 1)]
  simp only [Units.val_mul, G_val]
  rw [prod01, gen0, gen1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def rho {R : Type} [CommRing R] (q : Rˣ) : B3 →* GL (Fin 2) R :=
  PresentedGroup.toGroup (f := G q) fun r hr => by
    simp only [braidRels3, Set.mem_singleton_iff] at hr
    subst hr
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [braid, mul_inv_cancel]

lemma rho_of {R : Type} [CommRing R] (q : Rˣ) (i : Fin 2) :
    rho q (PresentedGroup.of i) = G q i := PresentedGroup.toGroup.of _

lemma hecke {R : Type} [CommRing R] (q : Rˣ) (i : Fin 2) :
    (heckeGen q i - (q : R) • 1) * (heckeGen q i + ((q⁻¹ : Rˣ) : R) • 1) = 0 := by
  fin_cases i
  · change (heckeGen q 0 - _) * (heckeGen q 0 + _) = 0
    rw [gen0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · change (heckeGen q 1 - _) * (heckeGen q 1 + _) = 0
    rw [gen1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma det_rho {R : Type} [CommRing R] (q : Rˣ) (w : B3) :
    (rho q w).val.det = (((-1 : Rˣ) ^ (expSum3 w).toAdd : Rˣ) : R) := by
  have h : (Matrix.GeneralLinearGroup.det).comp (rho q)
      = (zpowersHom Rˣ (-1)).comp expSum3 := by
    apply PresentedGroup.ext
    intro i
    have e : expSum3 (PresentedGroup.of i) = Multiplicative.ofAdd (1 : ℤ) :=
      PresentedGroup.toGroup.of _
    apply Units.ext
    simp only [MonoidHom.comp_apply, rho_of, e]
    simpa [zpowersHom_apply, G_val] using det_gen q i
  have h2 := congrArg Units.val (DFunLike.congr_fun h w)
  simpa [zpowersHom_apply] using h2

lemma twist {R : Type} [CommRing R] (q : Rˣ) :
    (rho q ((PresentedGroup.of (0 : Fin 2) * PresentedGroup.of (1 : Fin 2)) ^ 3)).val = 1 := by
  rw [map_pow, map_mul, rho_of, rho_of]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, G_val]
  rw [prod01]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

lemma prim (N : ℕ) (hN : 3 ≤ N) : IsPrimitiveRoot (soNRoot N : ℂ) (4 * N) := by
  have h := Complex.isPrimitiveRoot_exp (4 * N) (by omega)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  convert h using 1
  simp only [soNRoot, Units.val_mk0]
  congr 1
  push_cast
  field_simp
  ring

lemma pow2N (N : ℕ) (hN : 3 ≤ N) : (soNRoot N : ℂ) ^ (2 * N) = -1 := by
  have h := prim N hN
  have h1 : (soNRoot N : ℂ) ^ (2 * N) * (soNRoot N : ℂ) ^ (2 * N) = 1 := by
    rw [← pow_add, ← h.pow_eq_one]; congr 1; ring
  rcases mul_self_eq_one_iff.mp h1 with h2 | h2
  · have := Nat.le_of_dvd (by omega) (h.dvd_of_pow_eq_one _ h2)
    omega
  · exact h2

lemma top_of {L : Submodule ℂ (Fin 2 → ℂ)} {v w : Fin 2 → ℂ} (hv : v ∈ L) (hw : w ∈ L)
    (hd : v 0 * w 1 - v 1 * w 0 ≠ 0) : L = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have : u = ((u 0 * w 1 - u 1 * w 0) / (v 0 * w 1 - v 1 * w 0)) • v
      + ((v 0 * u 1 - v 1 * u 0) / (v 0 * w 1 - v 1 * w 0)) • w := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; ring
  rw [this]
  exact L.add_mem (L.smul_mem _ hv) (L.smul_mem _ hw)

lemma irred (q : ℂˣ) (hq : (q : ℂ) ^ 6 ≠ 1) (L : Submodule ℂ (Fin 2 → ℂ))
    (hL : ∀ i : Fin 2, ∀ v ∈ L, (heckeGen q i).mulVec v ∈ L) : L = ⊥ ∨ L = ⊤ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hb, ht⟩ := hcon
  obtain ⟨v, hv, hv0⟩ := L.ne_bot_iff.mp hb
  have a := not_not.mp (mt (top_of hv (hL 0 v hv)) ht)
  have b := not_not.mp (mt (top_of hv (hL 1 v hv)) ht)
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  simp only [gen0, gen1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val] at a b
  have a' : v 1 * (v 1 - ((q : ℂ) ^ 2 + 1) * v 0) = 0 := by
    field_simp at a
    linear_combination a
  have b' : v 0 * (((q : ℂ) ^ 2 + 1) * v 1 - (q : ℂ) ^ 2 * v 0) = 0 := by
    field_simp at b
    linear_combination b
  have h0 : v 0 ≠ 0 := by
    intro h
    apply hv0
    have : v 1 = 0 := by simpa [h] using a'
    ext i; fin_cases i <;> assumption
  have h1 : v 1 ≠ 0 := by
    intro h
    simp [h, h0] at b'
  have a2 := (mul_eq_zero.mp a').resolve_left h1
  have b2 := (mul_eq_zero.mp b').resolve_left h0
  have c : v 0 * ((q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1) = 0 := by
    linear_combination b2 - ((q : ℂ) ^ 2 + 1) * a2
  have c2 := (mul_eq_zero.mp c).resolve_left h0
  exact hq (by linear_combination ((q : ℂ) ^ 2 - 1) * c2)

lemma pow6 (q : ℂˣ) (hq : (q : ℂ) ^ 4 - (q : ℂ) ^ 2 + 1 = 0) (i : Fin 2) :
    heckeGen q i ^ 6 = -1 := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  set c : ℂ := (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) with hc
  have hc2 : c ^ 2 = -1 := by
    rw [hc, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination hq
  have hs : heckeGen q i ^ 2 = c • heckeGen q i + 1 := by
    have h := hecke q i
    have hm : ((q⁻¹ : ℂˣ) : ℂ) * (q : ℂ) = 1 := by simp
    rw [sub_mul, mul_add, mul_add] at h
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hm, one_smul] at h
    rw [hc, sub_smul, pow_two, ← sub_eq_zero, ← h]
    abel
  have h3 : heckeGen q i ^ 3 = c • 1 := by
    rw [pow_succ, hs, add_mul, smul_mul_assoc, ← pow_two, hs, smul_add, smul_smul, ← pow_two,
      hc2]
    simp
  rw [show 6 = 3 * 2 from rfl, pow_mul, h3, smul_pow, hc2]
  simp

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_27717.main := by
  refine ⟨fun R _ q => ⟨rho q, fun i => by rw [rho_of, G_val], hecke q, det_rho q, twist q⟩,
    fun N hN _ => ⟨pow2N N hN, (prim N hN).pow_eq_one, irred _ fun h => ?_⟩, fun i => ?_⟩
  · have := Nat.le_of_dvd (by omega) ((prim N hN).dvd_of_pow_eq_one _ h)
    omega
  · have h6 := pow2N 3 le_rfl
    have hne : (OMA.S_mo_27717.soNRoot 3 : ℂ) ^ 2 + 1 ≠ 0 := by
      intro h
      have h4 : (OMA.S_mo_27717.soNRoot 3 : ℂ) ^ 4 = 1 := by
        linear_combination ((OMA.S_mo_27717.soNRoot 3 : ℂ) ^ 2 - 1) * h
      have := Nat.le_of_dvd (by omega) ((prim 3 le_rfl).dvd_of_pow_eq_one _ h4)
      omega
    have h := pow6 (OMA.S_mo_27717.soNRoot 3) (by
      apply (mul_eq_zero.mp _).resolve_left hne
      norm_num at h6
      linear_combination h6) i
    refine ⟨h, ?_⟩
    rw [show 12 = 6 * 2 from rfl, pow_mul, h]
    simp
