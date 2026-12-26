import OMAStatements.S_mo_20465

namespace OMA.P_mo_20465

open OMA.S_mo_20465

section Pillar1_Proofs

lemma padicInt_norm_natCast_eq_one_of_not_dvd (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hndvd : ¬ p ∣ n) :
    ‖(n : ℤ_[p])‖ = 1 := by
  have hp : Nat.Prime p := Fact.out
  have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hbez : (1 : ℤ) = (n : ℤ) * Nat.gcdA n p + (p : ℤ) * Nat.gcdB n p := by
    have h := Nat.gcd_eq_gcd_ab n p
    rw [hcop.gcd_eq_one] at h
    simpa using h
  have hcast : (1 : ℤ_[p]) = (n : ℤ_[p]) * (Nat.gcdA n p : ℤ_[p]) +
      (p : ℤ_[p]) * (Nat.gcdB n p : ℤ_[p]) := by
    exact_mod_cast hbez
  have hle : ‖(n : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  by_contra hne
  have hlt : ‖(n : ℤ_[p])‖ < 1 := lt_of_le_of_ne hle hne
  have h1 : ‖(n : ℤ_[p]) * (Nat.gcdA n p : ℤ_[p])‖ < 1 := by
    rw [norm_mul]
    calc ‖(n : ℤ_[p])‖ * ‖(Nat.gcdA n p : ℤ_[p])‖
        ≤ ‖(n : ℤ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = ‖(n : ℤ_[p])‖ := mul_one _
      _ < 1 := hlt
  have h2 : ‖(p : ℤ_[p]) * (Nat.gcdB n p : ℤ_[p])‖ < 1 := by
    rw [norm_mul, PadicInt.norm_p]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    calc (p : ℝ)⁻¹ * ‖(Nat.gcdB n p : ℤ_[p])‖
        ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
      _ = (p : ℝ)⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hmax : ‖(1 : ℤ_[p])‖ ≤ max ‖(n : ℤ_[p]) * (Nat.gcdA n p : ℤ_[p])‖
      ‖(p : ℤ_[p]) * (Nat.gcdB n p : ℤ_[p])‖ := by
    rw [hcast]
    exact IsUltrametricDist.norm_add_le_max _ _
  rw [norm_one] at hmax
  exact lt_irrefl 1 (lt_of_le_of_lt hmax (max_lt h1 h2))

lemma padic_norm_natCast_eq_one_of_not_dvd (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hndvd : ¬ p ∣ n) :
    ‖(n : ℚ_[p])‖ = 1 := by
  have := padicInt_norm_natCast_eq_one_of_not_dvd p hndvd
  simpa [PadicInt.norm_def] using this

lemma padic_norm_natCast_lt_one_of_dvd (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hdvd : p ∣ n) :
    ‖(n : ℚ_[p])‖ < 1 := by
  have hp : Nat.Prime p := Fact.out
  rcases hdvd with ⟨k, rfl⟩
  have hcast : ((p * k : ℕ) : ℚ_[p]) = (((p : ℤ_[p]) * (k : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
    push_cast; rfl
  rw [hcast, ← PadicInt.norm_def, norm_mul, PadicInt.norm_p]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  calc (p : ℝ)⁻¹ * ‖(k : ℤ_[p])‖
      ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
    _ = (p : ℝ)⁻¹ := mul_one _
    _ < 1 := inv_lt_one_of_one_lt₀ hp1

lemma padic_norm_le_one_iff_mem_zLoc (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ‖(q : ℚ_[p])‖ ≤ 1 ↔ q ∈ zLoc p := by
  have hp : Nat.Prime p := Fact.out
  have hden_ne : (q.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_div : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hnorm_div : ‖(q : ℚ_[p])‖ = ‖(q.num : ℚ_[p])‖ / ‖(q.den : ℚ_[p])‖ := by
    rw [hq_div, norm_div]
  have hden_pos : 0 < ‖(q.den : ℚ_[p])‖ := norm_pos_iff.mpr hden_ne
  constructor
  · intro hle hdvd
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hnot_dvd_num : ¬ p ∣ q.num.natAbs := fun hnum =>
      hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hnum hdvd)
    have hnorm_num : ‖(q.num : ℚ_[p])‖ = 1 := by
      have h1 : ‖(q.num : ℚ_[p])‖ = ‖(q.num.natAbs : ℚ_[p])‖ := by
        cases Int.natAbs_eq q.num with
        | inl h => rw [h, Int.cast_natCast]; simp
        | inr h => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]; simp
      rw [h1]
      exact padic_norm_natCast_eq_one_of_not_dvd p hnot_dvd_num
    have hnorm_den_lt : ‖(q.den : ℚ_[p])‖ < 1 :=
      padic_norm_natCast_lt_one_of_dvd p hdvd
    rw [hnorm_div, hnorm_num, div_le_one hden_pos] at hle
    linarith
  · intro hnot_dvd
    have hnorm_den : ‖(q.den : ℚ_[p])‖ = 1 :=
      padic_norm_natCast_eq_one_of_not_dvd p hnot_dvd
    have hnorm_num : ‖(q.num : ℚ_[p])‖ ≤ 1 := by
      have : ‖(q.num : ℚ_[p])‖ = ‖(q.num : ℤ_[p])‖ := by
        rw [PadicInt.norm_def]; rfl
      rw [this]
      exact PadicInt.norm_le_one _
    rw [hnorm_div, hnorm_den, div_one]
    exact hnorm_num

lemma mem_zLoc_iff_exists_padicInt (p : ℕ) [Fact p.Prime] (q : ℚ) :
    q ∈ zLoc p ↔ ∃ z : ℤ_[p], (z : ℚ_[p]) = (q : ℚ_[p]) := by
  rw [← padic_norm_le_one_iff_mem_zLoc p q]
  constructor
  · intro hle
    exact ⟨⟨(q : ℚ_[p]), hle⟩, rfl⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact z.property

lemma isUnit_zLoc_iff_exists_padicInt_unit (p : ℕ) [Fact p.Prime] (q : ℚ) :
    (∃ u : (zLoc p)ˣ, ((u : zLoc p) : ℚ) = q) ↔
    (∃ u : ℤ_[p]ˣ, ((u : ℤ_[p]) : ℚ_[p]) = (q : ℚ_[p])) := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : zLoc p) : ℚ) ∈ zLoc p := (u : zLoc p).2
    have h2 : (((u⁻¹ : (zLoc p)ˣ) : zLoc p) : ℚ) ∈ zLoc p := ((u⁻¹ : (zLoc p)ˣ) : zLoc p).2
    obtain ⟨z1, hz1⟩ := (mem_zLoc_iff_exists_padicInt p _).mp h1
    obtain ⟨z2, hz2⟩ := (mem_zLoc_iff_exists_padicInt p _).mp h2
    have hmul : z1 * z2 = 1 := by
      apply Subtype.ext
      change (z1 : ℚ_[p]) * (z2 : ℚ_[p]) = 1
      rw [hz1, hz2, ← Rat.cast_mul]
      have hu : ((u : zLoc p) : ℚ) * (((u⁻¹ : (zLoc p)ˣ) : zLoc p) : ℚ) = 1 := by
        exact_mod_cast Units.mul_inv u
      rw [hu, Rat.cast_one]
    refine ⟨⟨z1, z2, hmul, mul_comm z1 z2 ▸ hmul⟩, hz1⟩
  · rintro ⟨u, hu⟩
    have hq_mem : q ∈ zLoc p :=
      (mem_zLoc_iff_exists_padicInt p q).mpr ⟨(u : ℤ_[p]), hu⟩
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero] at hu
      have hu0 : (u : ℤ_[p]) = 0 := Subtype.ext hu
      exact u.ne_zero hu0
    have hinv_eq : (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = ((q⁻¹ : ℚ) : ℚ_[p]) := by
      have h1 : ((u : ℤ_[p]) : ℚ_[p]) * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 := by
        change (((u * u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1
        simp
      rw [hu] at h1
      have hq_ne' : (q : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
      rw [Rat.cast_inv]
      exact eq_inv_of_mul_eq_one_right h1
    have hinv_mem : q⁻¹ ∈ zLoc p :=
      (mem_zLoc_iff_exists_padicInt p q⁻¹).mpr ⟨(u⁻¹ : ℤ_[p]ˣ), hinv_eq⟩
    refine ⟨⟨⟨q, hq_mem⟩, ⟨q⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hq_ne),
      Subtype.ext (inv_mul_cancel₀ hq_ne)⟩, rfl⟩

lemma mat_lift_zLoc_iff_padicInt (p : ℕ) [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) :
    (∃ A₀ : Matrix (Fin n) (Fin n) (zLoc p), A₀.map (zLoc p).subtype = A) ↔
    (∃ Ap : Matrix (Fin n) (Fin n) ℤ_[p],
      Ap.map (algebraMap ℤ_[p] ℚ_[p]) = A.map (Rat.castHom ℚ_[p])) := by
  constructor
  · rintro ⟨A₀, rfl⟩
    have hmem : ∀ i j, ((A₀ i j : zLoc p) : ℚ) ∈ zLoc p := fun i j => (A₀ i j).2
    choose z hz using fun i j => (mem_zLoc_iff_exists_padicInt p _).mp (hmem i j)
    refine ⟨Matrix.of z, ?_⟩
    ext i j
    simpa [Matrix.map_apply] using hz i j
  · rintro ⟨Ap, hAp⟩
    have hmem : ∀ i j, A i j ∈ zLoc p := fun i j => by
      apply (mem_zLoc_iff_exists_padicInt p (A i j)).mpr
      refine ⟨Ap i j, ?_⟩
      have hij := congrFun (congrFun hAp i) j
      simpa [Matrix.map_apply] using hij
    refine ⟨Matrix.of (fun i j => ⟨A i j, hmem i j⟩), ?_⟩
    ext i j
    rfl

lemma mat_map_injective {α β : Type*} {n : ℕ} {f : α → β} (hf : Function.Injective f)
    {A B : Matrix (Fin n) (Fin n) α} (h : A.map f = B.map f) : A = B := by
  ext i j
  exact hf (congrFun (congrFun h i) j)

lemma gl_lift_zLoc_iff_padicInt (p : ℕ) [Fact p.Prime] (n : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    (∃ M₀ : Matrix.GeneralLinearGroup (Fin n) (zLoc p),
      M₀.val.map (zLoc p).subtype = M.val) ↔
    (∃ Mp : Matrix.GeneralLinearGroup (Fin n) ℤ_[p],
      Mp.val.map (algebraMap ℤ_[p] ℚ_[p]) = M.val.map (Rat.castHom ℚ_[p])) := by
  have hsub_inj : Function.Injective (zLoc p).subtype := Subtype.val_injective
  have halg_inj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := Subtype.val_injective
  constructor
  · rintro ⟨M₀, hM₀⟩
    obtain ⟨Mp_val, hMp_val⟩ := (mat_lift_zLoc_iff_padicInt p M.val).mp ⟨M₀.val, hM₀⟩
    have hM₀_inv : M₀.inv.map (zLoc p).subtype = M.inv := by
      have hmul : (M₀.val.map (zLoc p).subtype) * (M₀.inv.map (zLoc p).subtype) = 1 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, M₀.val_inv, map_one]
      rw [hM₀] at hmul
      calc M₀.inv.map (zLoc p).subtype
          = (M.inv * M.val) * (M₀.inv.map (zLoc p).subtype) := by rw [M.inv_val, one_mul]
        _ = M.inv * (M.val * (M₀.inv.map (zLoc p).subtype)) := by rw [Matrix.mul_assoc]
        _ = M.inv := by rw [hmul, mul_one]
    obtain ⟨Mp_inv, hMp_inv⟩ := (mat_lift_zLoc_iff_padicInt p M.inv).mp ⟨M₀.inv, hM₀_inv⟩
    have hvi : Mp_val * Mp_inv = 1 := by
      apply mat_map_injective halg_inj
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_one,
        RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hMp_val, hMp_inv,
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, M.val_inv, map_one]
    have hiv : Mp_inv * Mp_val = 1 := by
      apply mat_map_injective halg_inj
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_one,
        RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hMp_inv, hMp_val,
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, M.inv_val, map_one]
    exact ⟨⟨Mp_val, Mp_inv, hvi, hiv⟩, hMp_val⟩
  · rintro ⟨Mp, hMp⟩
    obtain ⟨M₀_val, hM₀_val⟩ := (mat_lift_zLoc_iff_padicInt p M.val).mpr ⟨Mp.val, hMp⟩
    have hMp_inv : Mp.inv.map (algebraMap ℤ_[p] ℚ_[p]) = M.inv.map (Rat.castHom ℚ_[p]) := by
      have hmul : (M.val.map (Rat.castHom ℚ_[p])) * (Mp.inv.map (algebraMap ℤ_[p] ℚ_[p])) = 1 := by
        rw [← hMp, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
          Mp.val_inv, map_one]
      have hleft : (M.inv.map (Rat.castHom ℚ_[p])) * (M.val.map (Rat.castHom ℚ_[p])) = 1 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, M.inv_val, map_one]
      calc Mp.inv.map (algebraMap ℤ_[p] ℚ_[p])
          = ((M.inv.map (Rat.castHom ℚ_[p])) * (M.val.map (Rat.castHom ℚ_[p]))) *
              (Mp.inv.map (algebraMap ℤ_[p] ℚ_[p])) := by rw [hleft, one_mul]
        _ = (M.inv.map (Rat.castHom ℚ_[p])) *
              ((M.val.map (Rat.castHom ℚ_[p])) * (Mp.inv.map (algebraMap ℤ_[p] ℚ_[p]))) := by
              rw [Matrix.mul_assoc]
        _ = M.inv.map (Rat.castHom ℚ_[p]) := by rw [hmul, mul_one]
    obtain ⟨M₀_inv, hM₀_inv⟩ := (mat_lift_zLoc_iff_padicInt p M.inv).mpr ⟨Mp.inv, hMp_inv⟩
    have hvi : M₀_val * M₀_inv = 1 := by
      apply mat_map_injective hsub_inj
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_one,
        RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hM₀_val, hM₀_inv, M.val_inv]
    have hiv : M₀_inv * M₀_val = 1 := by
      apply mat_map_injective hsub_inj
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_one,
        RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hM₀_inv, hM₀_val, M.inv_val]
    exact ⟨⟨M₀_val, M₀_inv, hvi, hiv⟩, hM₀_val⟩

end Pillar1_Proofs

section Pillar2_Proofs

lemma padicInt_gl_det_norm_eq_one (p : ℕ) [Fact p.Prime] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) :
    ‖((M.val.map (algebraMap ℤ_[p] ℚ_[p])).det)‖ = 1 := by
  have hdet_map : (M.val.map (algebraMap ℤ_[p] ℚ_[p])).det = algebraMap ℤ_[p] ℚ_[p] M.val.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [hdet_map]
  have hle1 : ‖algebraMap ℤ_[p] ℚ_[p] M.val.det‖ ≤ 1 := M.val.det.property
  have hle2 : ‖algebraMap ℤ_[p] ℚ_[p] M.inv.det‖ ≤ 1 := M.inv.det.property
  have hmul : algebraMap ℤ_[p] ℚ_[p] M.val.det * algebraMap ℤ_[p] ℚ_[p] M.inv.det = 1 := by
    have h1 : M.val.det * M.inv.det = 1 := by
      rw [← Matrix.det_mul, M.val_inv, Matrix.det_one]
    have h2 := congrArg (algebraMap ℤ_[p] ℚ_[p]) h1
    simpa only [map_mul, map_one] using h2
  have hnorm_mul : ‖algebraMap ℤ_[p] ℚ_[p] M.val.det‖ * ‖algebraMap ℤ_[p] ℚ_[p] M.inv.det‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  nlinarith [norm_nonneg (algebraMap ℤ_[p] ℚ_[p] M.val.det),
    norm_nonneg (algebraMap ℤ_[p] ℚ_[p] M.inv.det)]

lemma pillar2 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (H H' : Matrix (Fin n) (Fin n) ℚ)
    (f : Matrix.GeneralLinearGroup (Fin n) ℚ) (c : ℚ)
    (hH : IsSymmPosDef H) (hH' : IsSymmPosDef H')
    (hsim : f.val.transpose * H' * f.val = c • H) :
    0 < c ∧
    ((∃ Hp : Matrix.GeneralLinearGroup (Fin n) ℤ_[p],
        Hp.val.map (algebraMap ℤ_[p] ℚ_[p]) = H.map (Rat.castHom ℚ_[p])) →
     (∃ Hp' : Matrix.GeneralLinearGroup (Fin n) ℤ_[p],
        Hp'.val.map (algebraMap ℤ_[p] ℚ_[p]) = H'.map (Rat.castHom ℚ_[p])) →
     (∃ fp : Matrix.GeneralLinearGroup (Fin n) ℤ_[p],
        fp.val.map (algebraMap ℤ_[p] ℚ_[p]) = f.val.map (Rat.castHom ℚ_[p])) →
     ∃ (f₀ : Matrix.GeneralLinearGroup (Fin n) (zLoc p))
       (H₀ H'₀ : Matrix (Fin n) (Fin n) (zLoc p))
       (c₀ : (zLoc p)ˣ),
       f₀.val.map (zLoc p).subtype = f.val ∧
       H₀.map (zLoc p).subtype = H ∧
       H'₀.map (zLoc p).subtype = H' ∧
       ((c₀ : zLoc p) : ℚ) = c ∧
       f₀.val.transpose * H'₀ * f₀.val = (c₀ : zLoc p) • H₀) := by
  have hc_pos : 0 < c := by
    let i0 : Fin n := ⟨0, by omega⟩
    let v : Fin n → ℚ := Pi.single i0 1
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congrFun h0 i0
      simp [v] at this
    have hfv_ne : f.val.mulVec v ≠ 0 := by
      intro h0
      have h1 : v = 0 := by
        calc v = (1 : Matrix (Fin n) (Fin n) ℚ).mulVec v := (Matrix.one_mulVec v).symm
          _ = (f.inv * f.val).mulVec v := by rw [f.inv_val]
          _ = f.inv.mulVec (f.val.mulVec v) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hv_ne h1
    have hpos1 : 0 < dotProduct v (H.mulVec v) := hH.2 v hv_ne
    have hpos2 : 0 < dotProduct (f.val.mulVec v) (H'.mulVec (f.val.mulVec v)) :=
      hH'.2 (f.val.mulVec v) hfv_ne
    have heq : dotProduct (f.val.mulVec v) (H'.mulVec (f.val.mulVec v)) =
        c * dotProduct v (H.mulVec v) := by
      calc dotProduct (f.val.mulVec v) (H'.mulVec (f.val.mulVec v))
          = dotProduct (Matrix.vecMul v f.val.transpose) (H'.mulVec (f.val.mulVec v)) := by
              rw [Matrix.vecMul_transpose]
        _ = dotProduct v (f.val.transpose.mulVec (H'.mulVec (f.val.mulVec v))) := by
              rw [← Matrix.dotProduct_mulVec]
        _ = dotProduct v ((f.val.transpose * H' * f.val).mulVec v) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = dotProduct v ((c • H).mulVec v) := by rw [hsim]
        _ = c * dotProduct v (H.mulVec v) := by
              rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith
  refine ⟨hc_pos, fun ⟨Hp, hHp⟩ ⟨Hp', hHp'⟩ ⟨fp, hfp⟩ => ?_⟩
  obtain ⟨f₀, hf₀⟩ := (gl_lift_zLoc_iff_padicInt p n f).mpr ⟨fp, hfp⟩
  obtain ⟨H₀, hH₀⟩ := (mat_lift_zLoc_iff_padicInt p H).mpr ⟨Hp.val, hHp⟩
  obtain ⟨H'₀, hH'₀⟩ := (mat_lift_zLoc_iff_padicInt p H').mpr ⟨Hp'.val, hHp'⟩
  -- Compute ‖(c : ℚ_[p])‖ = 1 via determinants
  have hdet_eq : (f.val.map (Rat.castHom ℚ_[p])).det ^ 2 *
      (H'.map (Rat.castHom ℚ_[p])).det =
      (c : ℚ_[p]) ^ n * (H.map (Rat.castHom ℚ_[p])).det := by
    have hmap : (f.val.map (Rat.castHom ℚ_[p])).transpose *
        (H'.map (Rat.castHom ℚ_[p])) * (f.val.map (Rat.castHom ℚ_[p])) =
        (c : ℚ_[p]) • (H.map (Rat.castHom ℚ_[p])) := by
      have h1 := congrArg (RingHom.mapMatrix (Rat.castHom ℚ_[p])) hsim
      rw [map_mul, map_mul] at h1
      have htr : RingHom.mapMatrix (Rat.castHom ℚ_[p]) f.val.transpose =
          (f.val.map (Rat.castHom ℚ_[p])).transpose := by
        ext i j; rfl
      rw [htr, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h1
      rw [h1]
      ext i j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    have hdet := congrArg Matrix.det hmap
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      Fintype.card_fin] at hdet
    ring_nf at hdet ⊢
    exact hdet
  have hnorm_f : ‖(f.val.map (Rat.castHom ℚ_[p])).det‖ = 1 := by
    rw [← hfp]; exact padicInt_gl_det_norm_eq_one p fp
  have hnorm_H : ‖(H.map (Rat.castHom ℚ_[p])).det‖ = 1 := by
    rw [← hHp]; exact padicInt_gl_det_norm_eq_one p Hp
  have hnorm_H' : ‖(H'.map (Rat.castHom ℚ_[p])).det‖ = 1 := by
    rw [← hHp']; exact padicInt_gl_det_norm_eq_one p Hp'
  have hnorm_c_pow : ‖(c : ℚ_[p])‖ ^ n = 1 := by
    have h := congrArg norm hdet_eq
    simp only [norm_mul, norm_pow, hnorm_f, hnorm_H, hnorm_H', one_pow, mul_one] at h
    exact h.symm
  have hnorm_c : ‖(c : ℚ_[p])‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖(c : ℚ_[p])‖ ^ n < 1 ^ n :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega)
      rw [one_pow, hnorm_c_pow] at this
      exact lt_irrefl 1 this
    · have : 1 ^ n < ‖(c : ℚ_[p])‖ ^ n :=
        pow_lt_pow_left₀ hgt (by norm_num) (by omega)
      rw [one_pow, hnorm_c_pow] at this
      exact lt_irrefl 1 this
  have hc_unit_p : ∃ u : ℤ_[p]ˣ, ((u : ℤ_[p]) : ℚ_[p]) = (c : ℚ_[p]) := by
    have hle : ‖(c : ℚ_[p])‖ ≤ 1 := le_of_eq hnorm_c
    have hinv_le : ‖((c : ℚ_[p])⁻¹)‖ ≤ 1 := by
      rw [norm_inv, hnorm_c, inv_one]
    have hc_ne : (c : ℚ_[p]) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm_c; norm_num at hnorm_c
    let z : ℤ_[p] := ⟨(c : ℚ_[p]), hle⟩
    let zinv : ℤ_[p] := ⟨(c : ℚ_[p])⁻¹, hinv_le⟩
    have hmul : z * zinv = 1 := Subtype.ext (mul_inv_cancel₀ hc_ne)
    exact ⟨⟨z, zinv, hmul, mul_comm z zinv ▸ hmul⟩, rfl⟩
  obtain ⟨c₀, hc₀⟩ := (isUnit_zLoc_iff_exists_padicInt_unit p c).mpr hc_unit_p
  refine ⟨f₀, H₀, H'₀, c₀, hf₀, hH₀, hH'₀, hc₀, ?_⟩
  apply mat_map_injective (Subtype.val_injective : Function.Injective (zLoc p).subtype)
  change (f₀.val.transpose * H'₀ * f₀.val).map (zLoc p).subtype =
    ((c₀ : zLoc p) • H₀).map (zLoc p).subtype
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  have htr : f₀.val.transpose.map (zLoc p).subtype = (f₀.val.map (zLoc p).subtype).transpose := by
    ext i j; rfl
  rw [htr, hf₀, hH'₀, hsim]
  ext i j
  simp [Matrix.map_apply, hc₀, ← hH₀]

end Pillar2_Proofs

section Pillar3_Proofs

lemma not_rat_sq_17 : ∀ q : ℚ, q ^ 2 ≠ 17 := by
  intro q hq
  have h1 : (q.num : ℚ) ^ 2 = 17 * (q.den : ℚ) ^ 2 := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hmul := congrArg (· * (q.den : ℚ) ^ 2) hq
    have hq_eq : q * (q.den : ℚ) = (q.num : ℚ) := by
      have hnd : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [hnd]
        _ = (q.num : ℚ) := div_mul_cancel₀ _ hd
    calc (q.num : ℚ) ^ 2 = (q * (q.den : ℚ)) ^ 2 := by rw [hq_eq]
      _ = q ^ 2 * (q.den : ℚ) ^ 2 := by ring
      _ = 17 * (q.den : ℚ) ^ 2 := hmul
  have h2 : q.num.natAbs ^ 2 = 17 * q.den ^ 2 := by
    have hint : q.num ^ 2 = 17 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
    have habs : ((q.num.natAbs : ℤ) ^ 2) = 17 * (q.den : ℤ) ^ 2 := by
      rwa [Int.natAbs_sq]
    exact_mod_cast habs
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h17_prime : Nat.Prime 17 := by norm_num
  have h17_dvd_num : 17 ∣ q.num.natAbs := by
    apply h17_prime.dvd_of_dvd_pow (n := 2)
    exact ⟨q.den ^ 2, h2⟩
  rcases h17_dvd_num with ⟨k, hk⟩
  rw [hk] at h2
  have h17_dvd_den_sq : 17 ∣ q.den ^ 2 := ⟨k ^ 2, by linarith⟩
  have h17_dvd_den : 17 ∣ q.den := h17_prime.dvd_of_dvd_pow h17_dvd_den_sq
  have h17_dvd_one : 17 ∣ 1 :=
    hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨k, hk⟩ h17_dvd_den
  omega

lemma not_rat_sq_one_add_two_mul_prime (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∀ q : ℚ, q ^ 2 ≠ (1 + 2 * p : ℚ) := by
  intro q hq
  have h1 : (q.num : ℚ) ^ 2 = (1 + 2 * p : ℚ) * (q.den : ℚ) ^ 2 := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hmul := congrArg (· * (q.den : ℚ) ^ 2) hq
    have hq_eq : q * (q.den : ℚ) = (q.num : ℚ) := by
      have hnd : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [hnd]
        _ = (q.num : ℚ) := div_mul_cancel₀ _ hd
    calc (q.num : ℚ) ^ 2 = (q * (q.den : ℚ)) ^ 2 := by rw [hq_eq]
      _ = q ^ 2 * (q.den : ℚ) ^ 2 := by ring
      _ = (1 + 2 * p : ℚ) * (q.den : ℚ) ^ 2 := hmul
  have h2 : q.num.natAbs ^ 2 = (1 + 2 * p) * q.den ^ 2 := by
    have hint : q.num ^ 2 = (1 + 2 * (p : ℤ)) * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
    have habs : ((q.num.natAbs : ℤ) ^ 2) = (1 + 2 * (p : ℤ)) * (q.den : ℤ) ^ 2 := by
      rwa [Int.natAbs_sq]
    exact_mod_cast habs
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hden_dvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨1 + 2 * p, by linarith⟩
  have hcop_sq : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (hcop.symm.pow 2 2)
  have hden_sq_eq_one : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_one (hcop_sq.dvd_of_dvd_mul_right (by
    rw [one_mul]; exact hden_dvd))
  rw [hden_sq_eq_one, mul_one] at h2
  have hodd_num : Odd q.num.natAbs := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    rcases heven with ⟨k, hk⟩
    rw [hk] at h2
    have hlin : 2 * (2 * k * k) = 1 + 2 * p := by linarith
    omega
  rcases hodd_num with ⟨k, hk⟩
  rw [hk] at h2
  have h4 : 2 * p = 4 * (k * k + k) := by linarith
  have h2_dvd_p : 2 ∣ p := ⟨k * k + k, by omega⟩
  have hp_eq_2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2_dvd_p).symm
  exact hp2 hp_eq_2

lemma exists_irrational_padic_unit (p : ℕ) [Fact p.Prime] :
    ∃ u : ℤ_[p]ˣ, ∀ q : ℚ, (q : ℚ_[p]) ≠ ((u : ℤ_[p]) : ℚ_[p]) := by
  have hp : Nat.Prime p := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 - Polynomial.C (17 : ℤ_[2])
    have hF1 : F.eval (1 : ℤ_[2]) = -(16 : ℤ_[2]) := by
      simp [F]; norm_num
    have hdF1 : F.derivative.eval (1 : ℤ_[2]) = (2 : ℤ_[2]) := by
      simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_C]
    have hnorm_2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
      simpa using (PadicInt.norm_p (p := 2))
    have hnorm_F1 : ‖F.eval (1 : ℤ_[2])‖ = (2 : ℝ)⁻¹ ^ 4 := by
      rw [hF1, norm_neg]
      have h16 : (16 : ℤ_[2]) = (2 : ℤ_[2]) ^ 4 := by norm_num
      rw [h16, norm_pow, hnorm_2]
    have hnorm_dF1 : ‖F.derivative.eval (1 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
      rw [hdF1, hnorm_2]
    have hlt : ‖F.eval (1 : ℤ_[2])‖ < ‖F.derivative.eval (1 : ℤ_[2])‖ ^ 2 := by
      rw [hnorm_F1, hnorm_dF1]
      norm_num
    obtain ⟨z, hz_root, _, _, _⟩ := hensels_lemma hlt
    have hz_sq : z ^ 2 = (17 : ℤ_[2]) := by
      have : z ^ 2 - 17 = 0 := by simpa [F] using hz_root
      exact sub_eq_zero.mp this
    have hz_norm : ‖z‖ = 1 := by
      have h17 : ‖((17 : ℕ) : ℤ_[2])‖ = 1 :=
        padicInt_norm_natCast_eq_one_of_not_dvd 2 (by norm_num)
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [← norm_pow, hz_sq]
        simpa using h17
      nlinarith [norm_nonneg z]
    have hz_unit : IsUnit z := (PadicInt.isUnit_iff).mpr hz_norm
    obtain ⟨u, hu⟩ := hz_unit
    refine ⟨u, fun q hq => ?_⟩
    have hq_sq : ((q : ℚ_[2]) ^ 2) = (17 : ℚ_[2]) := by
      rw [hq, hu]
      have h := congrArg (algebraMap ℤ_[2] ℚ_[2]) hz_sq
      rw [map_pow, map_ofNat] at h
      exact h
    have hq_sq_rat : q ^ 2 = 17 := by
      apply Rat.cast_injective (α := ℚ_[2])
      simpa only [Rat.cast_pow, Rat.cast_ofNat] using hq_sq
    exact not_rat_sq_17 q hq_sq_rat
  · let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C ((1 + 2 * p : ℕ) : ℤ_[p])
    have hF1 : F.eval (1 : ℤ_[p]) = -((2 * p : ℕ) : ℤ_[p]) := by
      simp [F]
    have hdF1 : F.derivative.eval (1 : ℤ_[p]) = (2 : ℤ_[p]) := by
      simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_C]
    have hnot_dvd_2 : ¬ p ∣ 2 := fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hnorm_2 : ‖((2 : ℕ) : ℤ_[p])‖ = 1 :=
      padicInt_norm_natCast_eq_one_of_not_dvd p hnot_dvd_2
    have hnorm_F1 : ‖F.eval (1 : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
      rw [hF1, norm_neg, Nat.cast_mul, norm_mul, hnorm_2, one_mul, PadicInt.norm_p]
    have hnorm_dF1 : ‖F.derivative.eval (1 : ℤ_[p])‖ = 1 := by
      rw [hdF1]
      simpa using hnorm_2
    have hlt : ‖F.eval (1 : ℤ_[p])‖ < ‖F.derivative.eval (1 : ℤ_[p])‖ ^ 2 := by
      rw [hnorm_F1, hnorm_dF1, one_pow]
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      exact inv_lt_one_of_one_lt₀ hp_gt1
    obtain ⟨z, hz_root, _, _, _⟩ := hensels_lemma hlt
    have hz_sq : z ^ 2 = ((1 + 2 * p : ℕ) : ℤ_[p]) := by
      have : z ^ 2 - ((1 + 2 * p : ℕ) : ℤ_[p]) = 0 := by simpa [F] using hz_root
      exact sub_eq_zero.mp this
    have hz_norm : ‖z‖ = 1 := by
      have hndvd : ¬ p ∣ (1 + 2 * p) := by
        intro h
        have h1 : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_left p 2)).mp h
        exact hp.not_dvd_one h1
      have h12p : ‖((1 + 2 * p : ℕ) : ℤ_[p])‖ = 1 :=
        padicInt_norm_natCast_eq_one_of_not_dvd p hndvd
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [← norm_pow, hz_sq, h12p]
      nlinarith [norm_nonneg z]
    have hz_unit : IsUnit z := (PadicInt.isUnit_iff).mpr hz_norm
    obtain ⟨u, hu⟩ := hz_unit
    refine ⟨u, fun q hq => ?_⟩
    have hq_sq : ((q : ℚ_[p]) ^ 2) = ((1 + 2 * p : ℚ) : ℚ_[p]) := by
      rw [hq, hu]
      have h := congrArg (algebraMap ℤ_[p] ℚ_[p]) hz_sq
      rw [map_pow, map_natCast] at h
      push_cast at h ⊢
      exact h
    have hq_sq_rat : q ^ 2 = (1 + 2 * p : ℚ) := by
      apply Rat.cast_injective (α := ℚ_[p])
      simpa only [Rat.cast_pow] using hq_sq
    exact not_rat_sq_one_add_two_mul_prime p hp hp2 q hq_sq_rat

end Pillar3_Proofs

section Pillar4_Proofs

lemma defQuat_mul_star {a b : ℚ} (x : DefQuat a b) :
    x * star x = DefQuat.ofRat (DefQuat.normSq a b x) := by
  change DefQuat.mul x (DefQuat.conj x) = DefQuat.ofRat (DefQuat.normSq a b x)
  cases x
  simp only [DefQuat.mul, DefQuat.conj, DefQuat.ofRat, DefQuat.normSq]
  congr 1 <;> ring

lemma defQuat_star_mul_re {a b : ℚ} (x : DefQuat a b) :
    (star x * x).re = DefQuat.normSq a b x := by
  change (DefQuat.mul (DefQuat.conj x) x).re = DefQuat.normSq a b x
  cases x
  simp only [DefQuat.mul, DefQuat.conj, DefQuat.normSq]
  ring

lemma defQuat_normSq_nonneg {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (x : DefQuat a b) :
    0 ≤ DefQuat.normSq a b x := by
  unfold DefQuat.normSq
  have h1 : 0 ≤ x.re ^ 2 := sq_nonneg _
  have h2 : 0 ≤ a * x.imI ^ 2 := mul_nonneg (le_of_lt ha) (sq_nonneg _)
  have h3 : 0 ≤ b * x.imJ ^ 2 := mul_nonneg (le_of_lt hb) (sq_nonneg _)
  have h4 : 0 ≤ a * b * x.imK ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt ha) (le_of_lt hb)) (sq_nonneg _)
  linarith

lemma defQuat_normSq_eq_zero_iff {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (x : DefQuat a b) :
    DefQuat.normSq a b x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    unfold DefQuat.normSq at h0
    have h1 : 0 ≤ x.re ^ 2 := sq_nonneg _
    have h2 : 0 ≤ a * x.imI ^ 2 := mul_nonneg (le_of_lt ha) (sq_nonneg _)
    have h3 : 0 ≤ b * x.imJ ^ 2 := mul_nonneg (le_of_lt hb) (sq_nonneg _)
    have h4 : 0 ≤ a * b * x.imK ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt ha) (le_of_lt hb)) (sq_nonneg _)
    have hr : x.re = 0 := by nlinarith
    have hi : x.imI = 0 := by
      have : a * x.imI ^ 2 = 0 := by linarith
      have : x.imI ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp this
    have hj : x.imJ = 0 := by
      have : b * x.imJ ^ 2 = 0 := by linarith
      have : x.imJ ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp this
    have hk : x.imK = 0 := by
      have hab : 0 < a * b := mul_pos ha hb
      have : a * b * x.imK ^ 2 = 0 := by linarith
      have : x.imK ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp this
    cases x
    simp only at hr hi hj hk
    subst hr hi hj hk
    rfl
  · rintro rfl
    change DefQuat.normSq a b DefQuat.zero = 0
    simp [DefQuat.normSq, DefQuat.zero]

lemma defQuat_sum_re {a b : ℚ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → DefQuat a b) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    change (f x).re + (∑ i ∈ s, f i).re = _
    rw [ih]

lemma rosati_positivity {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (g : ℕ)
    (X : Matrix (Fin g) (Fin g) (DefQuat a b)) :
    (∑ i : Fin g, ((X.conjTranspose * X) i i).re) =
      ∑ i : Fin g, ∑ j : Fin g, DefQuat.normSq a b (X i j) ∧
    0 ≤ (∑ i : Fin g, ((X.conjTranspose * X) i i).re) ∧
    ((∑ i : Fin g, ((X.conjTranspose * X) i i).re) = 0 ↔ X = 0) := by
  have hsum : (∑ i : Fin g, ((X.conjTranspose * X) i i).re) =
      ∑ i : Fin g, ∑ j : Fin g, DefQuat.normSq a b (X i j) := by
    calc (∑ i : Fin g, ((X.conjTranspose * X) i i).re)
        = ∑ i : Fin g, ∑ j : Fin g, (star (X j i) * X j i).re := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mul_apply, defQuat_sum_re]
            rfl
      _ = ∑ i : Fin g, ∑ j : Fin g, DefQuat.normSq a b (X j i) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            exact defQuat_star_mul_re (X j i)
      _ = ∑ i : Fin g, ∑ j : Fin g, DefQuat.normSq a b (X i j) := by
            rw [Finset.sum_comm]
  have hnn : 0 ≤ ∑ i : Fin g, ∑ j : Fin g, DefQuat.normSq a b (X i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => defQuat_normSq_nonneg ha hb (X i j)
  refine ⟨hsum, hsum ▸ hnn, ?_⟩
  rw [hsum]
  constructor
  · intro h0
    ext i j
    have hi : ∑ j' : Fin g, DefQuat.normSq a b (X i j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => defQuat_normSq_nonneg ha hb (X i' j')).mp h0 i (Finset.mem_univ i)
    have hij : DefQuat.normSq a b (X i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
        defQuat_normSq_nonneg ha hb (X i j')).mp hi j (Finset.mem_univ j)
    exact (defQuat_normSq_eq_zero_iff ha hb (X i j)).mp hij
  · rintro rfl
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact (defQuat_normSq_eq_zero_iff ha hb 0).mpr rfl

lemma rosati_similitude_pos {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (g : ℕ) (hg : 1 ≤ g)
    (X : Matrix (Fin g) (Fin g) (DefQuat a b)) (c : ℚ) (hX : X ≠ 0)
    (hsim : X.conjTranspose * X =
      (DefQuat.ofRat c : DefQuat a b) • (1 : Matrix (Fin g) (Fin g) (DefQuat a b))) :
    0 < c := by
  have ⟨_, hnn, hiff⟩ := rosati_positivity ha hb g X
  have hpos : 0 < ∑ i : Fin g, ((X.conjTranspose * X) i i).re :=
    lt_of_le_of_ne hnn (fun h0 => hX (hiff.mp h0.symm))
  have hdiag : ∀ i : Fin g, ((X.conjTranspose * X) i i).re = c := by
    intro i
    rw [hsim, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rfl
  have htr : (∑ i : Fin g, ((X.conjTranspose * X) i i).re) = (g : ℚ) * c := by
    simp [hdiag]
  rw [htr] at hpos
  have hg_pos : (0 : ℚ) < (g : ℚ) := by exact_mod_cast (by omega : 0 < g)
  nlinarith

lemma unitary_nonabelian {a b : ℚ} (g : ℕ) (hg : 2 ≤ g) :
    ∃ U V : Matrix (Fin g) (Fin g) (DefQuat a b),
      U.conjTranspose * U = 1 ∧ V.conjTranspose * V = 1 ∧ U * V ≠ V * U := by
  let i0 : Fin g := ⟨0, by omega⟩
  let i1 : Fin g := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let σ : Equiv.Perm (Fin g) := Equiv.swap i0 i1
  let U : Matrix (Fin g) (Fin g) (DefQuat a b) :=
    Matrix.of (fun i j => if j = σ i then 1 else 0)
  let V : Matrix (Fin g) (Fin g) (DefQuat a b) :=
    Matrix.diagonal (fun i => if i = i0 then (1 : DefQuat a b) else -1)
  have hU : U.conjTranspose * U = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hterm : ∀ k : Fin g, U.conjTranspose i k * U k j =
        if i = σ k ∧ j = σ k then (1 : DefQuat a b) else 0 := by
      intro k
      change star (if i = σ k then (1 : DefQuat a b) else 0) *
        (if j = σ k then 1 else 0) = _
      by_cases h1 : i = σ k <;> by_cases h2 : j = σ k <;> simp [h1, h2]
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      have : (∑ k : Fin g, if i = σ k ∧ i = σ k then (1 : DefQuat a b) else 0) =
          ∑ k : Fin g, if k = σ.symm i then (1 : DefQuat a b) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = σ.symm i
        · subst hk; simp
        · have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
          simp [hk, hne]
      rw [this, Finset.sum_ite_eq']
      simp
    · rw [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hij (h1.trans h2.symm)
  have hV : V.conjTranspose * V = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hV_star : V.conjTranspose = V := by
      ext r c
      by_cases hrc : r = c
      · subst hrc
        by_cases hr : r = i0 <;> simp [V, hr]
      · simp [V, hrc, Ne.symm hrc]
    rw [hV_star, ← Matrix.mul_apply, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i0 <;> simp [hi]
    · simp [hij]
  have hne : U * V ≠ V * U := by
    intro heq
    have h01_eq := congrFun (congrFun heq i0) i1
    rw [Matrix.mul_apply, Matrix.mul_apply] at h01_eq
    have hlhs : (∑ k : Fin g, U i0 k * V k i1) = (-1 : DefQuat a b) := by
      have : ∀ k : Fin g, U i0 k * V k i1 = if k = i1 then (-1 : DefQuat a b) else 0 := by
        intro k
        by_cases hk : k = i1
        · subst hk
          have hσ0 : σ i0 = i1 := Equiv.swap_apply_left i0 i1
          simp [U, V, hσ0, h01.symm]
        · simp [U, V, hk]
      simp_rw [this]
      rw [Finset.sum_ite_eq']
      simp
    have hrhs : (∑ k : Fin g, V i0 k * U k i1) = (1 : DefQuat a b) := by
      have : ∀ k : Fin g, V i0 k * U k i1 = if k = i0 then (1 : DefQuat a b) else 0 := by
        intro k
        by_cases hk : k = i0
        · subst hk
          have hσ0 : σ i0 = i1 := Equiv.swap_apply_left i0 i1
          simp [U, V, hσ0]
        · simp [U, V, hk, Matrix.diagonal_apply_ne _ (Ne.symm hk)]
      simp_rw [this]
      rw [Finset.sum_ite_eq']
      simp
    rw [hlhs, hrhs] at h01_eq
    have hre := congrArg DefQuat.re h01_eq
    change (DefQuat.neg DefQuat.one).re = DefQuat.one.re at hre
    norm_num [DefQuat.neg, DefQuat.one] at hre
  exact ⟨U, V, hU, hV, hne⟩

lemma lagrange_prime_to_two_similitude (g : ℕ) (hg : 1 ≤ g) (m : ℕ) (hm : Odd m) :
    ∃ X : Matrix (Fin g) (Fin g) (DefQuat 1 1),
      (∀ i j, DefQuat.IsIntegral (X i j)) ∧
      X.conjTranspose * X =
        (DefQuat.ofRat (m : ℚ) : DefQuat 1 1) • (1 : Matrix (Fin g) (Fin g) (DefQuat 1 1)) ∧
      (∃ Y : Matrix (Fin g) (Fin g) (DefQuat 1 1),
        (∀ i j, DefQuat.IsPLocal 2 (Y i j)) ∧ X * Y = 1 ∧ Y * X = 1) ∧
      (1 < m →
        X.conjTranspose * X ≠ 1 ∧
        ¬ ∃ Y : Matrix (Fin g) (Fin g) (DefQuat 1 1),
          (∀ i j, DefQuat.IsIntegral (Y i j)) ∧ X * Y = 1) := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares m
  let q : DefQuat 1 1 := ⟨(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ)⟩
  have hq_norm : DefQuat.normSq 1 1 q = (m : ℚ) := by
    simp only [DefQuat.normSq, q, one_mul]
    have hcast : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℚ) = (m : ℚ) := by
      exact_mod_cast habcd
    push_cast at hcast
    exact hcast
  have hq_mul_star : q * star q = DefQuat.ofRat (m : ℚ) := by
    rw [defQuat_mul_star, hq_norm]
  have hq_star_mul : star q * q = DefQuat.ofRat (m : ℚ) := by
    have h1 := defQuat_mul_star (star q)
    rw [star_star] at h1
    rw [h1]
    have hns : DefQuat.normSq 1 1 (star q) = DefQuat.normSq 1 1 q := by
      change DefQuat.normSq 1 1 (DefQuat.conj q) = DefQuat.normSq 1 1 q
      simp [DefQuat.normSq, DefQuat.conj, q]
    rw [hns, hq_norm]
  let X : Matrix (Fin g) (Fin g) (DefQuat 1 1) := Matrix.diagonal (fun _ => q)
  have hX_int : ∀ i j, DefQuat.IsIntegral (X i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [X, Matrix.diagonal_apply_eq]
      exact ⟨⟨a, by simp [q]⟩, ⟨b, by simp [q]⟩, ⟨c, by simp [q]⟩, ⟨d, by simp [q]⟩⟩
    · simp only [X, Matrix.diagonal_apply_ne _ hij]
      exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  have hX_sim : X.conjTranspose * X =
      (DefQuat.ofRat (m : ℚ) : DefQuat 1 1) • (1 : Matrix (Fin g) (Fin g) (DefQuat 1 1)) := by
    have hX_ct : X.conjTranspose = Matrix.diagonal (fun _ => star q) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [X]
      · simp [X, hij, Ne.symm hij]
    rw [hX_ct, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, hq_star_mul]
    · simp [hij]
  have hm_pos : 0 < m := by
    rcases hm with ⟨k, rfl⟩; omega
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_not_dvd : ¬ 2 ∣ m := by
    rcases hm with ⟨k, rfl⟩; omega
  have hminv_loc : ((m : ℚ)⁻¹) ∈ zLoc 2 := by
    rw [← padic_norm_le_one_iff_mem_zLoc 2 ((m : ℚ)⁻¹)]
    rw [Rat.cast_inv, Rat.cast_natCast, norm_inv,
      padic_norm_natCast_eq_one_of_not_dvd 2 hm_not_dvd, inv_one]
  let qinv : DefQuat 1 1 := DefQuat.ofRat ((m : ℚ)⁻¹) * star q
  have hq_qinv : q * qinv = 1 := by
    have hcomm : q * DefQuat.ofRat ((m : ℚ)⁻¹) = DefQuat.ofRat ((m : ℚ)⁻¹) * q := by
      change DefQuat.mul q (DefQuat.ofRat ((m : ℚ)⁻¹)) = DefQuat.mul (DefQuat.ofRat ((m : ℚ)⁻¹)) q
      simp only [DefQuat.mul, DefQuat.ofRat]
      congr 1 <;> ring
    calc q * qinv = (q * DefQuat.ofRat ((m : ℚ)⁻¹)) * star q := by
            simp only [qinv, mul_assoc]
      _ = DefQuat.ofRat ((m : ℚ)⁻¹) * (q * star q) := by rw [hcomm, mul_assoc]
      _ = DefQuat.ofRat ((m : ℚ)⁻¹) * DefQuat.ofRat (m : ℚ) := by rw [hq_mul_star]
      _ = 1 := by
            change DefQuat.mul (DefQuat.ofRat ((m : ℚ)⁻¹)) (DefQuat.ofRat (m : ℚ)) = DefQuat.one
            simp only [DefQuat.mul, DefQuat.ofRat, DefQuat.one]
            congr 1 <;> simp [hm_ne]
  have hqinv_q : qinv * q = 1 := by
    calc qinv * q = DefQuat.ofRat ((m : ℚ)⁻¹) * (star q * q) := by simp only [qinv, mul_assoc]
      _ = DefQuat.ofRat ((m : ℚ)⁻¹) * DefQuat.ofRat (m : ℚ) := by rw [hq_star_mul]
      _ = 1 := by
            change DefQuat.mul (DefQuat.ofRat ((m : ℚ)⁻¹)) (DefQuat.ofRat (m : ℚ)) = DefQuat.one
            simp only [DefQuat.mul, DefQuat.ofRat, DefQuat.one]
            congr 1 <;> simp [hm_ne]
  let Y0 : Matrix (Fin g) (Fin g) (DefQuat 1 1) := Matrix.diagonal (fun _ => qinv)
  have hY0_loc : ∀ i j, DefQuat.IsPLocal 2 (Y0 i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Y0, Matrix.diagonal_apply_eq]
      have hre : qinv.re = (m : ℚ)⁻¹ * (a : ℚ) := by
        change (DefQuat.mul (DefQuat.ofRat ((m : ℚ)⁻¹)) (DefQuat.conj q)).re = _
        simp [DefQuat.mul, DefQuat.ofRat, DefQuat.conj, q]
      have hi : qinv.imI = (m : ℚ)⁻¹ * (-(b : ℚ)) := by
        change (DefQuat.mul (DefQuat.ofRat ((m : ℚ)⁻¹)) (DefQuat.conj q)).imI = _
        simp [DefQuat.mul, DefQuat.ofRat, DefQuat.conj, q]
      have hj : qinv.imJ = (m : ℚ)⁻¹ * (-(c : ℚ)) := by
        change (DefQuat.mul (DefQuat.ofRat ((m : ℚ)⁻¹)) (DefQuat.conj q)).imJ = _
        simp [DefQuat.mul, DefQuat.ofRat, DefQuat.conj, q]
      have hk : qinv.imK = (m : ℚ)⁻¹ * (-(d : ℚ)) := by
        change (DefQuat.mul (DefQuat.ofRat ((m : ℚ)⁻¹)) (DefQuat.conj q)).imK = _
        simp [DefQuat.mul, DefQuat.ofRat, DefQuat.conj, q]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre]; exact (zLoc 2).mul_mem hminv_loc (natCast_mem (zLoc 2) a)
      · rw [hi]; exact (zLoc 2).mul_mem hminv_loc ((zLoc 2).neg_mem (natCast_mem (zLoc 2) b))
      · rw [hj]; exact (zLoc 2).mul_mem hminv_loc ((zLoc 2).neg_mem (natCast_mem (zLoc 2) c))
      · rw [hk]; exact (zLoc 2).mul_mem hminv_loc ((zLoc 2).neg_mem (natCast_mem (zLoc 2) d))
    · simp only [Y0, Matrix.diagonal_apply_ne _ hij]
      exact ⟨(zLoc 2).zero_mem, (zLoc 2).zero_mem, (zLoc 2).zero_mem, (zLoc 2).zero_mem⟩
  have hXY0 : X * Y0 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hq_qinv]
    · simp [hij]
  have hY0X : Y0 * X = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hqinv_q]
    · simp [hij]
  refine ⟨X, hX_int, hX_sim, ⟨Y0, hY0_loc, hXY0, hY0X⟩, fun hm1 => ?_⟩
  let i0 : Fin g := ⟨0, by omega⟩
  constructor
  · intro heq1
    rw [hX_sim] at heq1
    have h00 := congrArg (fun M : Matrix (Fin g) (Fin g) (DefQuat 1 1) => (M i0 i0).re) heq1
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    change (m : ℚ) = (DefQuat.one (a := 1) (b := 1)).re at h00
    simp only [DefQuat.one] at h00
    have : m = 1 := by exact_mod_cast h00
    omega
  · rintro ⟨Y, hY_int, hXY⟩
    have h00 : q * Y i0 i0 = 1 := by
      have h := congrFun (congrFun hXY i0) i0
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      have hterm : ∀ k : Fin g, X i0 k * Y k i0 = if k = i0 then q * Y i0 i0 else 0 := by
        intro k
        by_cases hk : k = i0
        · subst hk; simp [X]
        · simp [X, hk, Ne.symm hk]
      simp_rw [hterm] at h
      rw [Finset.sum_ite_eq'] at h
      simpa using h
    have hns_mul : ∀ x y : DefQuat 1 1,
        DefQuat.normSq 1 1 (x * y) = DefQuat.normSq 1 1 x * DefQuat.normSq 1 1 y := by
      intro x y
      change DefQuat.normSq 1 1 (DefQuat.mul x y) = DefQuat.normSq 1 1 x * DefQuat.normSq 1 1 y
      cases x; cases y
      simp only [DefQuat.normSq, DefQuat.mul, one_mul]
      ring
    have hns_one : DefQuat.normSq 1 1 (1 : DefQuat 1 1) = 1 := by
      change DefQuat.normSq 1 1 DefQuat.one = 1
      norm_num [DefQuat.normSq, DefQuat.one]
    have h1 : (m : ℚ) * DefQuat.normSq 1 1 (Y i0 i0) = 1 := by
      have := congrArg (DefQuat.normSq 1 1) h00
      rw [hns_mul, hq_norm, hns_one] at this
      exact this
    rcases hY_int i0 i0 with ⟨⟨z0, hz0⟩, ⟨z1, hz1⟩, ⟨z2, hz2⟩, ⟨z3, hz3⟩⟩
    have hns_int : DefQuat.normSq 1 1 (Y i0 i0) =
        ((z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 : ℤ) : ℚ) := by
      simp only [DefQuat.normSq, hz0, hz1, hz2, hz3, one_mul]
      push_cast
      ring
    rw [hns_int] at h1
    have hint : (m : ℤ) * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2) = 1 := by exact_mod_cast h1
    have hnn : 0 ≤ z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 := by positivity
    have hm2 : (2 : ℤ) ≤ (m : ℤ) := by omega
    have hcases : z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = 0 ∨
        1 ≤ z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 := by omega
    rcases hcases with h0 | h1' <;> nlinarith

end Pillar4_Proofs

end OMA.P_mo_20465

open OMA.S_mo_20465 OMA.P_mo_20465

theorem OMA.solution : type_of% @OMA.S_mo_20465.main :=
  ⟨fun p _ =>
    ⟨mem_zLoc_iff_exists_padicInt p,
     isUnit_zLoc_iff_exists_padicInt_unit p,
     gl_lift_zLoc_iff_padicInt p⟩,
   fun p _ n hn H H' f c hH hH' hsim => pillar2 p n hn H H' f c hH hH' hsim,
   fun p _ => exists_irrational_padic_unit p,
   ⟨fun _ _ ha hb =>
     ⟨fun x => ⟨defQuat_mul_star x, defQuat_normSq_nonneg ha hb x,
        defQuat_normSq_eq_zero_iff ha hb x⟩,
      fun g X => rosati_positivity ha hb g X,
      fun g hg X c hX hsim => rosati_similitude_pos ha hb g hg X c hX hsim,
      fun g hg => unitary_nonabelian g hg⟩,
    fun g hg m hm => lagrange_prime_to_two_similitude g hg m hm⟩⟩
