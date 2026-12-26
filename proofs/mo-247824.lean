import OMAStatements.S_mo_247824
import Mathlib

open PowerSeries Polynomial OMA.S_mo_247824

namespace Aux247824

lemma cc_coeff {n : ℕ} (M : Mat n) (i : ℕ) :
    constantCoeff (M.charpoly.coeff i) = (M.map (constantCoeff (R := ℂ))).charpoly.coeff i := by
  rw [Matrix.charpoly_map, Polynomial.coeff_map]

lemma det_factor {m : ℕ} (M : Mat (m + 1)) (hM : M ∈ iwahoriRadical (m + 1)) (hg : AffineGeneric M) :
    ∃ y : ℂ⟦X⟧, constantCoeff y ≠ 0 ∧
      ((Equiv.Perm.sign (finRotate (m + 1)) : ℤ) : ℂ⟦X⟧) * M.det = y * PowerSeries.X := by
  have hq : ∀ i, ∃ q, M i 0 = PowerSeries.X * q := fun i => by
    obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.2 (hM i 0 (Fin.zero_le i))
    exact ⟨q, hq⟩
  choose q hq using hq
  let Y : Mat (m + 1) := fun i j => Fin.lastCases (motive := fun _ => ℂ⟦X⟧) (q i) (fun j => M i j.succ) j
  let D : Fin (m + 1) → ℂ⟦X⟧ := fun j => Fin.lastCases (motive := fun _ => ℂ⟦X⟧) PowerSeries.X (fun _ => 1) j
  have hY1 : ∀ i, Y i (Fin.last m) = q i := fun i => Fin.lastCases_last
  have hY2 : ∀ i (j : Fin m), Y i j.castSucc = M i j.succ := fun i j => Fin.lastCases_castSucc _
  have hD1 : D (Fin.last m) = PowerSeries.X := Fin.lastCases_last
  have hD2 : ∀ j : Fin m, D j.castSucc = 1 := fun j => Fin.lastCases_castSucc _
  have hfac : M.submatrix id (finRotate (m + 1)) = Y * Matrix.diagonal D := by
    ext1 i j
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, finRotate_succ_apply]
    induction j using Fin.lastCases with
    | last => rw [Fin.last_add_one, hY1, hD1, hq, mul_comm]
    | cast j => rw [Fin.coeSucc_eq_succ, hY2, hD2, mul_one]
  refine ⟨Y.det, ?_, ?_⟩
  · have hup : (Y.map (constantCoeff (R := ℂ))).IsUpperTriangular := by
      intro i j hji
      change constantCoeff (Y i j) = 0
      change j < i at hji
      induction j using Fin.lastCases with
      | last => exact absurd hji (not_lt.2 (Fin.le_last i))
      | cast j =>
        rw [hY2]
        exact hM i j.succ (Fin.castSucc_lt_iff_succ_le.1 hji)
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.det_of_isUpperTriangular hup,
      Finset.prod_ne_zero_iff]
    intro i _
    change constantCoeff (Y i i) ≠ 0
    induction i using Fin.lastCases with
    | last =>
      rw [hY1]
      have := hg.2
      rw [hq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
      exact this
    | cast i => rw [hY2]; exact hg.1 i
  · rw [← Matrix.det_permute', hfac, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_castSucc, hD1]
    simp [hD2]

lemma iwahori_type {m : ℕ} (M : Mat (m + 1)) (hM : M ∈ iwahoriRadical (m + 1)) (hg : AffineGeneric M) :
    HasType M {m + 1} := by
  have hmon := M.charpoly_monic
  have hdeg : M.charpoly.natDegree = m + 1 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hE : M.charpoly.IsEisensteinAt (Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      simp
    · intro i hi
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, cc_coeff]
      have hup : (M.map (constantCoeff (R := ℂ))).IsUpperTriangular := fun i j hji => hM i j (le_of_lt hji)
      rw [Matrix.charpoly_of_isUpperTriangular _ hup]
      have h0 : ∀ i, (M.map (constantCoeff (R := ℂ))) i i = 0 := fun i => hM i i le_rfl
      simp only [h0, map_zero, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Polynomial.coeff_X_pow, if_neg]
      omega
    · obtain ⟨y, hy, hdet⟩ := det_factor M hM hg
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro hdvd
      apply hy
      have h1 : (PowerSeries.X : ℂ⟦X⟧) ^ 2 ∣ y * PowerSeries.X := by
        rw [← hdet, Matrix.det_eq_sign_charpoly_coeff]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hdvd _) _
      rw [pow_two] at h1
      exact PowerSeries.X_dvd_iff.1 ((mul_dvd_mul_iff_right PowerSeries.X_ne_zero).1 h1)
  have hirr : Irreducible M.charpoly :=
    hE.irreducible PowerSeries.span_X_isPrime hmon.isPrimitive (by omega)
  have hirr' : Irreducible (M.map (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ))).charpoly := by
    rw [Matrix.charpoly_map]
    exact (hmon.irreducible_iff_irreducible_map_fraction_map).1 hirr
  refine ⟨hirr'.squarefree, {(M.map (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ))).charpoly}, ?_,
    Multiset.prod_singleton _, ?_⟩
  · intro p hp
    rw [Multiset.mem_singleton.1 hp]
    exact ⟨Matrix.charpoly_monic _, hirr'⟩
  · rw [Multiset.map_singleton, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

lemma split_type {n : ℕ} (M : Mat n) (s : Finset (LaurentSeries ℂ)) (hs : s.card = n)
    (h : ∀ r ∈ s, (M.map (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ))).charpoly.IsRoot r) :
    HasType M (Multiset.replicate n 1) := by
  classical
  set q := (M.map (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ))).charpoly with hq
  have hmon : q.Monic := Matrix.charpoly_monic _
  have hdeg : q.natDegree = n := by rw [hq, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h1 : s.val ≤ q.roots := by
    rw [Multiset.le_iff_subset s.nodup]
    intro r hr
    exact (Polynomial.mem_roots hmon.ne_zero).2 (h r hr)
  have h2 : s.val = q.roots := Multiset.eq_of_le_of_card_le h1 (by
    rw [Finset.card_val, hs, ← hdeg]; exact Polynomial.card_roots' q)
  have h3 : (s.val.map fun a => Polynomial.X - Polynomial.C a).prod = q := by
    rw [h2]
    apply Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    rw [← h2, Finset.card_val, hs, hdeg]
  refine ⟨?_, s.val.map fun a => Polynomial.X - Polynomial.C a, ?_, h3, ?_⟩
  · rw [← hq, ← h3]
    exact ((Polynomial.separable_prod_X_sub_C_iff' (f := fun a : LaurentSeries ℂ => a) (s := s)).2
      fun _ _ _ _ h => h).squarefree
  · intro p hp
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.1 hp
    exact ⟨Polynomial.monic_X_sub_C b, Polynomial.irreducible_X_sub_C b⟩
  · rw [Multiset.map_map]
    have : (natDegree ∘ fun a : LaurentSeries ℂ => Polynomial.X - Polynomial.C a) = fun _ => 1 := by
      funext a; exact Polynomial.natDegree_X_sub_C a
    rw [this, Multiset.map_const', Finset.card_val, hs]

lemma hev (f : Polynomial ℂ⟦X⟧) (a : ℂ⟦X⟧) :
    (PowerSeries.constantCoeff (f.eval a) : ℂ) =
      (f.map (PowerSeries.constantCoeff (R := ℂ))).eval (PowerSeries.constantCoeff a : ℂ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

lemma lift_root (p : Polynomial ℂ⟦X⟧) (hpm : p.Monic) (hg : (p.map (PowerSeries.constantCoeff (R := ℂ))).Separable)
    (r : ℂ) (hr : (p.map (PowerSeries.constantCoeff (R := ℂ))).IsRoot r) :
    ∃ a : ℂ⟦X⟧, p.IsRoot a ∧ (PowerSeries.constantCoeff a : ℂ) = r := by
  have h1 : p.eval (PowerSeries.C r) ∈ Ideal.span {(PowerSeries.X : ℂ⟦X⟧)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hev, PowerSeries.constantCoeff_C]
    exact hr
  have h2 : IsUnit (p.derivative.eval (PowerSeries.C r)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hev, PowerSeries.constantCoeff_C, ← Polynomial.derivative_map,
      isUnit_iff_ne_zero]
    exact hg.eval₂_derivative_ne_zero (RingHom.id ℂ) hr
  obtain ⟨a, ha, h3⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}) p hpm
    (PowerSeries.C r) h1 (h2.map _)
  refine ⟨a, ha, ?_⟩
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C] at h3
  exact sub_eq_zero.1 h3

lemma hyperspecial_type {n : ℕ} (M : Mat n) (hM : M ∈ hyperspecialRadical n) (hg : LeadingGeneric M) :
    HasType M (Multiset.replicate n 1) := by
  classical
  have hN : ∀ i j, ∃ q, M i j = PowerSeries.X * q := fun i j => by
    obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.2 (hM i j)
    exact ⟨q, hq⟩
  choose N0 hN0 using hN
  let N : Mat n := N0
  have hN : M = (PowerSeries.X : ℂ⟦X⟧) • N := by
    ext1 i j
    rw [Matrix.smul_apply, smul_eq_mul]; exact hN0 i j
  have hlead : M.map (PowerSeries.coeff 1) = N.map (PowerSeries.constantCoeff (R := ℂ)) := by
    ext1 i j
    rw [Matrix.map_apply, Matrix.map_apply, hN0 i j, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold LeadingGeneric at hg
  rw [hlead, Matrix.charpoly_map] at hg
  set p := N.charpoly with hp
  have hpm : p.Monic := Matrix.charpoly_monic _
  set p0 := p.map (PowerSeries.constantCoeff (R := ℂ)) with hp0
  have lift := lift_root p hpm hg
  choose! a ha1 ha2 using lift
  have hp0ne : p0 ≠ 0 := (hpm.map _).ne_zero
  have hinj : Function.Injective (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)) := IsFractionRing.injective _ _
  refine split_type M (p0.roots.toFinset.image
    fun r => algebraMap ℂ⟦X⟧ (LaurentSeries ℂ) (PowerSeries.X * a r)) ?_ ?_
  · rw [Finset.card_image_of_injOn, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hg),
      ← (IsAlgClosed.splits p0).natDegree_eq_card_roots, hp0, hpm.natDegree_map, hp,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    intro r hr r' hr' h
    have hr1 : p0.IsRoot r := (Polynomial.mem_roots hp0ne).1 (by simpa using hr)
    have hr2 : p0.IsRoot r' := (Polynomial.mem_roots hp0ne).1 (by simpa using hr')
    have := mul_left_cancel₀ PowerSeries.X_ne_zero (hinj h)
    rw [← ha2 r hr1, ← ha2 r' hr2, this]
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
    have hr1 : p0.IsRoot r := (Polynomial.mem_roots hp0ne).1 (by simpa using hr)
    rw [Matrix.charpoly_map]
    apply Polynomial.IsRoot.map
    have h1 : p.eval (a r) = 0 := ha1 r hr1
    rw [hp, Matrix.eval_charpoly] at h1
    change M.charpoly.eval _ = 0
    rw [Matrix.eval_charpoly, hN]
    have : Matrix.scalar (Fin n) (PowerSeries.X * a r) - (PowerSeries.X : ℂ⟦X⟧) • N =
        (PowerSeries.X : ℂ⟦X⟧) • (Matrix.scalar (Fin n) (a r) - N) := by
      rw [smul_sub]
      congr 1
      ext1 i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij]
    rw [this, Matrix.det_smul, h1, mul_zero]

end Aux247824

open Aux247824 in
theorem OMA.solution : type_of% @OMA.S_mo_247824.main := by
  classical
  refine ⟨fun m => ⟨⟨fun i j => if i.val + 1 = j.val then 1 else if i = Fin.last m ∧ j = 0 then
    PowerSeries.X else 0, ?_, ?_, ?_⟩, fun M hM hg => iwahori_type M hM hg⟩,
    fun n => ⟨⟨Matrix.diagonal fun i => PowerSeries.X * PowerSeries.C ((i.val : ℂ)), ?_, ?_⟩,
      fun M hM hg => hyperspecial_type M hM hg⟩⟩
  · intro i j hji
    have h1 : ¬ i.val + 1 = j.val := by
      have : j.val ≤ i.val := hji
      omega
    simp only [if_neg h1]
    split_ifs <;> simp
  · intro i
    simp
  · simp
  · intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  · unfold LeadingGeneric
    have : (Matrix.diagonal fun i : Fin n => PowerSeries.X * PowerSeries.C ((i.val : ℂ))).map
        (PowerSeries.coeff 1) = Matrix.diagonal fun i : Fin n => (i.val : ℂ) := by
      ext i j
      by_cases h : i = j
      · subst h
        rw [Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C]
      · rw [Matrix.map_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]
    rw [this, Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
    intro i j hij
    have h : (i.val : ℂ) = j.val := hij
    exact Fin.ext (by exact_mod_cast h)
