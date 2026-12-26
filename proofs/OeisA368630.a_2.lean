import FormalConjectures.OEIS.«368630»

open PowerSeries Finset OeisA368630 Function

noncomputable section
variable {F G D A B C : ℚ⟦X⟧} {n : ℕ}

lemma s : HasSubst (X * D) := .of_constantCoeff_zero' (by simp)

lemma cs : coeff n (F.subst (X * D)) = ∑ k ∈ range (n + 1), coeff k F * coeff (n - k) (D ^ k) := by
  rw [coeff_subst' s, finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun k hk => by
    by_contra h; exact hk (by simp_all [mul_pow, coeff_X_pow_mul'])]
  exact sum_congr rfl fun k hk => by simp [mul_pow, coeff_X_pow_mul', mem_range_succ_iff.1 hk]

def Hz (F : ℚ⟦X⟧) := ∀ n, ∃ z : ℤ, (n.factorial : ℚ) * coeff n F = z

lemma hm (hF : Hz F) (hG : Hz G) : Hz (F * G) := fun n => by
  choose f hf using hF; choose g hg using hG
  refine ⟨∑ p ∈ antidiagonal n, n.choose p.1 * f p.1 * g p.2, ?_⟩
  rw [coeff_mul, mul_sum]; push_cast
  refine sum_congr rfl fun ⟨i, j⟩ hp => ?_
  obtain rfl := mem_antidiagonal.1 hp
  rw [← hf, ← hg, Nat.cast_add_choose]; field_simp

lemma hp (hF : Hz F) : ∀ k, Hz (F ^ k)
  | 0 => fun n => ⟨if n = 0 then 1 else 0, by cases n <;> simp⟩
  | k + 1 => pow_succ F k ▸ hm (hp hF k) hF

lemma hsub (hF : Hz F) (hD : Hz D) : Hz (F.subst (X * D)) := fun n => by
  choose f hf using hF; choose g hg using fun k => hp hD k
  refine ⟨∑ k ∈ range (n + 1), n.choose k * f k * g k (n - k), ?_⟩
  rw [cs, mul_sum]; push_cast
  refine sum_congr rfl fun k hk => ?_
  rw [← hf, ← hg, Nat.cast_choose ℚ (mem_range_succ_iff.1 hk)]; field_simp

lemma he : Hz (exp ℚ) := fun n => ⟨1, by simp [coeff_exp, Nat.factorial_ne_zero]⟩

lemma eqc {k : ℕ} (h : X ^ n ∣ F - G) (hk : k < n) : coeff k F = coeff k G :=
  sub_eq_zero.1 (by simpa using X_pow_dvd_iff.1 h k hk)

lemma S (hf : X ^ (n + 1) ∣ F - G) (hA : X ^ n ∣ A - B) :
    X ^ (n + 1) ∣ F.subst (X * A) - G.subst (X * B) :=
  X_pow_dvd_iff.2 fun m hm => by
    rw [map_sub, cs, cs, sub_eq_zero]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range_succ_iff.1 hk
    congr 1
    · exact eqc hf (by omega)
    · rcases k with _ | k
      · rfl
      · exact eqc (hA.trans (sub_dvd_pow_sub_pow _ _ _)) (by omega)

def Φ (B : ℚ⟦X⟧) := subst (X * B ^ 2) (subst (X * B ^ 3) (exp ℚ) : ℚ⟦X⟧)

lemma ct (h : X ^ n ∣ B - C) : X ^ (n + 1) ∣ Φ B - Φ C :=
  S (S (by simp) (h.trans (sub_dvd_pow_sub_pow _ _ 3))) (h.trans (sub_dvd_pow_sub_pow _ _ 2))

lemma stab : ∀ n m, n ≤ m → X ^ n ∣ Φ^[m] 1 - Φ^[n] 1
  | 0, _, _ => by simp
  | n + 1, 0, h => by omega
  | n + 1, m + 1, h => by simpa only [iterate_succ_apply'] using ct (stab n m (by omega))

def L := mk fun n => coeff n (Φ^[n + 1] 1)

lemma La (n : ℕ) : X ^ n ∣ L - Φ^[n] 1 := X_pow_dvd_iff.2 fun k hk => by
  rw [map_sub, L, coeff_mk, sub_eq_zero]
  exact (eqc (stab (k + 1) n hk) (by omega)).symm

lemma Lf : Φ L = L := ext fun n => by
  simpa [L, iterate_succ_apply'] using eqc (ct (La n)) (by omega)

lemma lz : ∀ k, Hz (Φ^[k] 1)
  | 0 => hp he 0
  | k + 1 => iterate_succ_apply' Φ k 1 ▸ hsub (hsub he (hp (lz k) 3)) (hp (lz k) 2)

lemma ax (hB0 : constantCoeff B = 1) (hB : F.subst (X * B ^ 2) = B)
    (hF : F = (exp ℚ).subst (X * B ^ 3)) :
    constantCoeff F = 1 ∧ F.subst (X * F⁻¹ ^ 2) = (exp ℚ).subst (X * F) := by
  have hF0 : constantCoeff F = 1 := by rw [hF, ← coeff_zero_eq_constantCoeff_apply, cs]; simp
  have hiF := PowerSeries.mul_inv_cancel F (by simp [hF0])
  have hi : B * F⁻¹.subst (X * B ^ 2) = 1 := by
    nth_rw 1 [← hB]; rw [← subst_mul s, hiF, ← coe_substAlgHom s, map_one]
  have hGH : (X * F⁻¹ ^ 2).subst (X * B ^ 2) = X := by
    rw [subst_mul s, subst_X s, subst_pow s, mul_assoc, ← mul_pow, hi, one_pow, mul_one]
  have hu : IsUnit (coeff 1 (X * B ^ 2)) := by simp [hB0]
  let J := (X * B ^ 2).substInvOfIsUnit hu
  have hJ := HasSubst.substInvOfIsUnit _ hu
  have hHJ := subst_substInvOfIsUnit_right _ (by simp) hu
  have hGJ := congrArg (subst J) hGH
  rw [subst_comp_subst_apply s hJ, hHJ, X_subst, subst_X hJ] at hGJ
  refine ⟨hF0, ?_⟩
  nth_rw 2 [hF]
  rw [subst_comp_subst_apply s s, subst_mul s, subst_X s, subst_pow s,
    show B.subst (X * F⁻¹ ^ 2) = F by rw [← hB, subst_comp_subst_apply s s, hGJ, hHJ, X_subst]]
  congr 1; linear_combination X * F * (F * F⁻¹ + 1) * hiF

lemma sp : ∃ c, IsGeneratingSequence c := by
  choose c hc using hsub he (hp (F := L) (fun n => by simpa [L] using lz (n + 1) n) 3)
  refine ⟨c, ?_⟩
  rw [IsGeneratingSequence, show egf c = subst (X * L ^ 3) (exp ℚ) by
    ext n; simp [egf, ← hc, Nat.factorial_ne_zero]]
  exact ax (by rw [← coeff_zero_eq_constantCoeff_apply]; simp [L, Φ, coeff_exp]) Lf rfl

end

theorem OMA.solution : type_of% @OeisA368630.a_2 := by
  have h : IsGeneratingSequence a := Classical.epsilon_spec sp
  rw [IsGeneratingSequence] at h
  set A := egf a
  have h1 := congrArg (coeff 1) h.2
  simp [cs, sum_range_succ, h.1] at h1
  have hi := congrArg (coeff 1) (PowerSeries.mul_inv_cancel A (by simp [h.1]))
  rw [coeff_one_mul] at hi
  simp [h.1, h1] at hi
  have h2 := congrArg (coeff 2) h.2
  norm_num [cs, sum_range_succ, coeff_one_pow, h.1, h1, show coeff 1 A⁻¹ = -1 by linarith] at h2
  norm_num [A, egf] at h2
  exact_mod_cast (by linarith : (a 2 : ℚ) = 7)
