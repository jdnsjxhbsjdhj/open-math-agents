import FormalConjectures.OEIS.«396843»

open PowerSeries OeisA396843

noncomputable section

def u (f : ℤ⟦X⟧) := X * f - 3 * X * f ^ 2
def o (f : ℤ⟦X⟧) := f.subst (u f)
lemma hs f : HasSubst (u f) := .of_constantCoeff_zero' (by simp [u])

lemma L (f g : ℤ⟦X⟧) (k m : ℕ) (hg0 : constantCoeff g = 0) (hg1 : coeff 1 g = 1)
    (H : ∀ i < k + 2, coeff i f = coeff i g) (hm : m < k + 4) :
    coeff m (o f) - coeff m (o g) = coeff m (X * (f - g)) := by
  have hf0 : constantCoeff f = 0 := by simpa [hg0] using H 0 (by omega)
  have hf1 : coeff 1 f = 1 := (H 1 (by omega)).trans hg1
  have hd : X ^ (k + 2) ∣ f - g := X_pow_dvd_iff.2 fun i hi => by simp [H i hi]
  have hu (h : ℤ⟦X⟧) : u h = X * (h - 3 * h ^ 2) := by unfold u; ring
  have hz {h : ℤ⟦X⟧} (h0 : constantCoeff h = 0) {i} (hi : m < 2 * i) : coeff m (u h ^ i) = 0 := by
    have h2 : X ^ 2 ∣ u h := by rw [sq, hu]; exact mul_dvd_mul_left X (X_dvd_iff.2 (by simp [h0]))
    exact X_pow_dvd_iff.1 (by simpa [← pow_mul] using pow_dvd_pow_of_dvd h2 i) m hi
  have h1 : X ^ (k + 4) ∣ u f - u g - X * (f - g) := by
    rw [show u f - u g - X * (f - g) = (f - g) * (X * (f + g)) * (-3) by unfold u; ring,
      pow_add X (k + 2) 2, sq]
    exact (mul_dvd_mul hd (mul_dvd_mul_left X (X_dvd_iff.2 (by simp [hf0, hg0])))).mul_right _
  have h2 : coeff m ((f - X).subst (u f) - (g - X).subst (u g)) = 0 := by
    rw [map_sub, coeff_subst' (hs f), coeff_subst' (hs g), sub_eq_zero]
    refine finsum_congr fun i => ?_
    rcases i with _ | _ | i
    · simp [hf0, hg0]
    · simp [hf1, hg1]
    · by_cases hi : m < 2 * (i + 2)
      · simp [hz hf0 hi, hz hg0 hi]
      · have hp : X ^ (k + 4) ∣ u f ^ (i + 2) - u g ^ (i + 2) := by
          rw [hu, hu, mul_pow, mul_pow, ← mul_sub, mul_comm (X ^ (i + 2)), pow_add X (k + 2) 2]
          exact mul_dvd_mul ((hd.trans ⟨1 - 3 * (f + g), by ring⟩).trans (sub_dvd_pow_sub_pow _ _ _))
            (pow_dvd_pow X (by omega))
        have := X_pow_dvd_iff.1 hp m hm
        simp_all [H (i + 2) (by omega), sub_eq_zero]
  have h := congrArg (coeff m) (show o f - o g - X * (f - g) =
      ((f - X).subst (u f) - (g - X).subst (u g)) + (u f - u g - X * (f - g)) by
    simp only [o, subst_sub (hs _), subst_X (hs _)]; ring)
  simp [h2, X_pow_dvd_iff.1 h1 m hm] at h; linarith

def f : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => -coeff (n + 3) (o (mk fun i => if _ : i < n + 2 then f i else 0))

lemma hX : o X = X ^ 2 - 3 * X ^ 3 := by rw [o, subst_X (hs _)]; unfold u; ring

lemma seo : o (mk f) = X ^ 2 := by
  ext m
  by_cases hm : m < 3
  · have h := L (mk f) X 0 m (by simp) (by simp)
      (fun i hi => by interval_cases i <;> simp [f]) (by omega)
    rw [hX] at h
    interval_cases m <;> simp [f, coeff_X_pow, coeff_succ_X_mul, coeff_mul_X_pow'] at h ⊢ <;> linarith
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    have h := L (mk f) (mk fun i => if _ : i < n + 2 then f i else 0) n (n + 3)
      (by simp [f]) (by simp [f]) (fun i hi => by simp [hi]) (by omega)
    rw [coeff_X_pow, if_neg (by omega)]
    rw [coeff_succ_X_mul] at h; simp [f] at h; linarith

end

theorem OMA.solution : type_of% @OeisA396843.a_3 := by
  have hS : SourceEquation series := Classical.epsilon_spec ⟨mk f, by simp [f], by simp [f], seo⟩
  have ho : o series = X ^ 2 := hS.2.2
  have h2 := L series X 0 3 (by simp) (by simp)
    (fun i hi => by interval_cases i <;> simp [hS.1, hS.2.1]) (by omega)
  rw [ho, hX] at h2
  simp [coeff_succ_X_mul, coeff_X_pow, coeff_mul_X_pow', coeff_X, map_ofNat] at h2
  have h3 := L series (X + 3 * X ^ 2) 1 4 (by simp) (by simp [coeff_mul_X_pow'])
    (fun i hi => by interval_cases i <;> simp [hS.1, hS.2.1, coeff_mul_X_pow', coeff_X, map_ofNat]; linarith)
    (by omega)
  have hg : coeff 4 (o (X + 3 * X ^ 2)) = -15 := by
    rw [o, ← coe_substAlgHom (hs _)]
    simp only [map_add, map_mul, map_pow, map_ofNat, coe_substAlgHom, subst_X (hs _)]
    unfold u; ring_nf; simp [coeff_X_pow, coeff_X_pow_mul', map_ofNat]
  have h30 : coeff 1 (3 : ℤ⟦X⟧) = 0 := by rw [← map_ofNat C 3, coeff_C]; simp
  rw [ho, hg] at h3
  simp [a, coeff_succ_X_mul, coeff_X_pow, coeff_mul_X_pow', coeff_X, h30] at h3 ⊢; linarith
