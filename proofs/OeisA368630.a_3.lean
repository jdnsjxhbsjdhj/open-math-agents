import FormalConjectures.OEIS.«368630»

open PowerSeries Finset OeisA368630

noncomputable section
lemma hs (D : ℚ⟦X⟧) : HasSubst (X * D) := .of_constantCoeff_zero' (by simp)

lemma cs (F D : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F.subst (X * D)) = ∑ k ∈ range (n + 1), coeff k F * coeff (n - k) (D ^ k) := by
  rw [coeff_subst' (hs D), finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun k hk => by
    by_contra h; exact hk (by simp_all [mul_pow, coeff_X_pow_mul'])]
  exact sum_congr rfl fun k hk => by simp [mul_pow, coeff_X_pow_mul', Nat.lt_succ_iff.1 (mem_range.1 hk)]

def Hz (F : ℚ⟦X⟧) : Prop := ∀ n, ∃ z : ℤ, (n.factorial : ℚ) * coeff n F = z

lemma hm {F G} (hF : Hz F) (hG : Hz G) : Hz (F * G) := fun n => by
  choose f hf using hF; choose g hg using hG
  refine ⟨∑ p ∈ antidiagonal n, n.choose p.1 * f p.1 * g p.2, ?_⟩
  rw [coeff_mul, mul_sum]; push_cast
  refine sum_congr rfl fun ⟨i, j⟩ hp => ?_
  obtain rfl := HasAntidiagonal.mem_antidiagonal.1 hp
  rw [← hf, ← hg]; dsimp
  have h := congrArg ((↑) : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j))
  simp at h; rw [← h]; ring

lemma hp {F} (hF : Hz F) : ∀ k, Hz (F ^ k)
  | 0 => fun n => ⟨if n = 0 then 1 else 0, by rw [pow_zero, coeff_one]; split_ifs <;> simp_all⟩
  | k + 1 => pow_succ F k ▸ hm (hp hF k) hF

lemma hsub {F D} (hF : Hz F) (hD : Hz D) : Hz (F.subst (X * D)) := fun n => by
  choose f hf using hF; choose g hg using fun k => hp hD k
  refine ⟨∑ k ∈ range (n + 1), n.choose k * f k * g k (n - k), ?_⟩
  rw [cs, mul_sum]; push_cast
  refine sum_congr rfl fun k hk => ?_
  rw [← hf, ← hg]
  have h := congrArg ((↑) : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  push_cast at h; rw [← h]; ring

lemma K (h : ℚ⟦X⟧) {a b : ℚ⟦X⟧} {e} (ha : HasSubst a) (hb : HasSubst b) (H : X ^ e ∣ a - b) :
    X ^ e ∣ h.subst a - h.subst b := X_pow_dvd_iff.2 fun n hn => by
  rw [map_sub, coeff_subst' ha, coeff_subst' hb, sub_eq_zero]
  refine finsum_congr fun k => ?_
  obtain ⟨q, hq⟩ := H.trans (sub_dvd_pow_sub_pow a b k)
  rw [sub_eq_iff_eq_add.1 hq]; simp [coeff_X_pow_mul', hn.not_ge]

def Φ (B : ℚ⟦X⟧) : ℚ⟦X⟧ := subst (X * B ^ 2) (subst (X * B ^ 3) (exp ℚ) : ℚ⟦X⟧)

lemma ct {B C : ℚ⟦X⟧} {n} (h : X ^ n ∣ B - C) : X ^ (n + 1) ∣ Φ B - Φ C := by
  have e (k) : X ^ (n + 1) ∣ X * B ^ k - X * C ^ k := by
    rw [← mul_sub, pow_succ']; exact mul_dvd_mul_left X (h.trans (sub_dvd_pow_sub_pow _ _ _))
  rw [Φ, Φ, ← sub_add_sub_cancel _ (subst (X * C ^ 2) (subst (X * B ^ 3) (exp ℚ) : ℚ⟦X⟧)), ← subst_sub (hs _)]
  refine dvd_add (K _ (hs _) (hs _) (e 2)) ?_
  obtain ⟨q, hq⟩ := K (exp ℚ) (hs _) (hs _) (e 3)
  rw [hq, subst_mul (hs _), subst_pow (hs _), subst_X (hs _), mul_pow, mul_assoc]; exact dvd_mul_right _ _

def it : ℕ → ℚ⟦X⟧
  | 0 => 1
  | k + 1 => Φ (it k)

lemma itd (k) : X ^ k ∣ it (k + 1) - it k := Nat.rec (by simp) (fun _ => ct) k

lemma stab {n m} (h : n ≤ m) : X ^ n ∣ it m - it n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [← sub_add_sub_cancel _ (it m)]; exact dvd_add ((pow_dvd_pow X (by omega)).trans (itd m)) ih

def L : ℚ⟦X⟧ := mk fun n => coeff n (it (n + 1))

lemma La (n) : X ^ n ∣ L - it n := X_pow_dvd_iff.2 fun k hk => by
  have := X_pow_dvd_iff.1 (stab (show k + 1 ≤ n by omega)) k (by omega)
  simp only [map_sub, L, coeff_mk] at this ⊢; linarith

lemma sp : ∃ c, IsGeneratingSequence c := by
  set F : ℚ⟦X⟧ := subst (X * L ^ 3) (exp ℚ)
  have he : Hz (exp ℚ) := fun n => ⟨1, by simp [coeff_exp, Nat.factorial_ne_zero]⟩
  have hiz (k) : Hz (it k) := Nat.rec (hp he 0) (fun _ ih => hsub (hsub he (hp ih 3)) (hp ih 2)) k
  choose c hc using hsub he (hp (F := L) (fun n => by obtain ⟨z, h⟩ := hiz (n + 1) n; exact ⟨z, by simpa [L] using h⟩) 3)
  have hE : egf c = F := by ext n; simp [egf, ← hc, Nat.factorial_ne_zero, F]
  have hF0 : constantCoeff F = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, cs]; simp
  have hL : subst (X * L ^ 2) F = L := by
    ext n
    have h1 := X_pow_dvd_iff.1 (ct (La (n + 1))) n (by omega)
    have h2 : coeff n (L - Φ (it (n + 1))) = 0 := X_pow_dvd_iff.1 (La (n + 2)) n (by omega)
    simp only [map_sub] at h1 h2; show coeff n (Φ L) = coeff n L; linarith
  have hiF : F⁻¹ * F = 1 := PowerSeries.inv_mul_cancel F (by simp [hF0])
  have hi : subst (X * L ^ 2) F⁻¹ * L = 1 := by
    have := congrArg (subst (X * L ^ 2)) hiF
    rwa [subst_mul (hs _), hL, ← coe_substAlgHom (hs _), map_one, coe_substAlgHom] at this
  have hGH : subst (X * L ^ 2) (X * F⁻¹ ^ 2) = X := by
    rw [subst_mul (hs _), subst_X (hs _), subst_pow (hs _)]
    linear_combination X * (subst (X * L ^ 2) F⁻¹ * L + 1) * hi
  have hu : IsUnit (coeff 1 (X * L ^ 2)) := by
    have L0 : constantCoeff L = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [L, it, Φ, cs, coeff_exp]
    simp [coeff_succ_X_mul, L0]
  have hJ := HasSubst.substInvOfIsUnit _ hu
  have hHJ := subst_substInvOfIsUnit_right (X * L ^ 2) (by simp) hu
  have hGJ := congrArg (subst ((X * L ^ 2).substInvOfIsUnit hu)) hGH
  rw [subst_comp_subst_apply (hs _) hJ, hHJ, X_subst, subst_X hJ] at hGJ
  have hLG : subst (X * F⁻¹ ^ 2) L = F := by
    rw [← hL, subst_comp_subst_apply (hs _) (hs _), hGJ, hHJ, X_subst]
  refine ⟨c, hE ▸ hF0, ?_⟩
  rw [hE]
  show subst (X * F⁻¹ ^ 2) (subst (X * L ^ 3) (exp ℚ)) = _
  rw [subst_comp_subst_apply (hs _) (hs _), subst_mul (hs _), subst_X (hs _), subst_pow (hs _), hLG]
  congr 1; linear_combination X * F * (F⁻¹ * F + 1) * hiF
end

theorem OMA.solution : type_of% @OeisA368630.a_3 := by
  have h : IsGeneratingSequence a := Classical.epsilon_spec sp
  have hM := PowerSeries.mul_inv_cancel (egf a) (by simp [h.1])
  have h1 := congrArg (coeff 1) h.2; have m1 := congrArg (coeff 1) hM
  have h2 := congrArg (coeff 2) h.2; have m2 := congrArg (coeff 2) hM
  have h3 := congrArg (coeff 3) h.2
  rw [coeff_mul] at m1 m2
  norm_num [cs, sum_range_succ, pow_succ, coeff_mul, Nat.antidiagonal_succ, constantCoeff_inv, h.1] at h1 m1 h2 m2 h3
  have hi : coeff 1 (egf a)⁻¹ = -1 := by linarith
  simp [h1, hi] at h2 m2 h3
  norm_num [egf] at h2 m2 h3
  exact_mod_cast (show (a 3 : ℚ) = 136 by linarith)
