import OMAReductions.R_oeis_a268298_R2

-- Credit: @vika527
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1c3b4912ed2f45dfcd817f1080e453373b3f5014/reductions/oeis-a268298.R1.lean#L4-L158 (via LTS Wiki)
-- @RoaringRagnar's residual_formula and its dependencies from PR #105075.
-- R2 imports only the sequence, so we include the cancellation argument here.
namespace A268298Cancellation
open OMA.S_oeis_a268298 Polynomial Finset


private def P (d e : ℕ) : ℤ := (-1 : ℤ)^(e-1) * ((3*d).choose (e-1) : ℤ)
private def M (d e : ℕ) : ℤ := (-1 : ℤ)^d * (e.choose (3*d-1) : ℤ)

private lemma coefficient_one_sub_X (k i : ℕ) :
    (((1-X) ^ k : ℤ[X]).coeff i) = (-1 : ℤ)^i * (k.choose i : ℤ) := by
  have h : ((1-X) ^ k : ℤ[X]) = C ((-1 : ℤ)^k) * (X + C (-1))^k := by
    rw [map_pow, ← mul_pow]
    congr 1
    simp [sub_eq_add_neg]
  rw [h,coeff_C_mul,coeff_X_add_C_pow]
  by_cases hi : i ≤ k
  · rw [← mul_assoc, ← pow_add, show k+(k-i)=i+2*(k-i) by omega, pow_add,pow_mul]
    norm_num
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]

private lemma positive_coefficient {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    ((X ^ d * (1-X^d)^(3*d) : ℤ[X]).coeff N) = if d ∣ N then P d (N/d) else 0 := by
  have he : (X ^ d * (1-X^d)^(3*d) : ℤ[X]) =
      expand ℤ d (X * (1-X)^(3*d)) := by
    simp [map_mul,map_sub,map_pow,expand_X]
  rw [he,coeff_expand hd]
  split_ifs with h
  · rw [← pow_one (X : ℤ[X]),coeff_X_pow_mul']
    have hpos : 1 ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdN)
    rw [if_pos hpos, pow_one, coefficient_one_sub_X]
    rfl
  · rfl

private def negativeTerm (d N : ℕ) : ℤ :=
  if 3 * d ^ 2 - d ≤ N ∧ d ∣ (N - (3 * d ^ 2 - d)) then
    (-1) ^ d * (Nat.choose (3*d + (N-(3*d^2-d))/d-1) ((N-(3*d^2-d))/d) : ℤ)
  else 0

private lemma negative_coefficient {d N : ℕ} (hd : 0 < d) :
    negativeTerm d N = if d ∣ N then M d (N/d) else 0 := by
  let T := 3*d^2-d
  have hT : T = d*(3*d-1) := by
    dsimp [T]
    rw [Nat.mul_sub_left_distrib,mul_one]
    congr 1
    ring
  have hTd : d ∣ T := hT ▸ dvd_mul_right _ _
  by_cases hD : d ∣ N
  · let e := N/d
    have he : N = d*e := (Nat.mul_div_cancel' hD).symm
    have hequiv : T ≤ N ↔ 3*d-1 ≤ e := by
      rw [hT,he]
      exact Nat.mul_le_mul_left_iff hd
    have hdiff : (N-T)/d = e-(3*d-1) := by
      rw [he,hT,← Nat.mul_sub_left_distrib, mul_comm d, Nat.mul_div_cancel _ hd]
    unfold negativeTerm
    change (if T ≤ N ∧ d ∣ N-T then (-1 : ℤ)^d * ((3*d+(N-T)/d-1).choose ((N-T)/d) : ℤ) else 0) = _
    rw [if_pos hD]
    by_cases h : T ≤ N
    · rw [if_pos ⟨h,Nat.dvd_sub hD hTd⟩,hdiff,show 3*d+(e-(3*d-1))-1=e by have := hequiv.mp h; omega]
      rw [Nat.choose_symm (hequiv.mp h)]
      rfl
    · have ht : e < 3*d-1 := Nat.lt_of_not_ge (fun hle => h (hequiv.mpr hle))
      rw [if_neg (fun hc => h hc.1)]
      simp [M,show N/d=e by rfl,Nat.choose_eq_zero_of_lt ht]
  · unfold negativeTerm
    rw [if_neg hD,if_neg]
    intro hex
    exact hD ((Nat.dvd_sub_iff_left hex.1 hTd).mp hex.2)

private lemma divisor_formula (N : ℕ) (hN : 0 < N) :
    a N = ∑ d ∈ N.divisors, (P d (N/d) + M d (N/d)) := by
  unfold a
  rw [if_neg hN.ne',zero_add,← Finset.sum_add_distrib]
  have hsub : N.divisors ⊆ Finset.Icc 1 N := by
    intro d hd
    have hD := (Nat.mem_divisors.mp hd).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hD hN,Nat.le_of_dvd hN hD⟩
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro d hd
    have hdN := (Finset.mem_Icc.mp (hsub hd))
    have hD := (Nat.mem_divisors.mp hd).1
    rw [positive_coefficient hdN.1 hdN.2]
    change (if d ∣ N then P d (N/d) else 0) + negativeTerm d N = _
    rw [negative_coefficient hdN.1]
    simp only [if_pos hD]
  · intro d hd hnot
    have hdN := Finset.mem_Icc.mp hd
    have hnd : ¬ d ∣ N := fun h => hnot (Nat.mem_divisors.mpr ⟨h,hN.ne'⟩)
    rw [positive_coefficient hdN.1 hdN.2, if_neg hnd]
    change 0 + negativeTerm d N = _
    rw [negative_coefficient hdN.1, if_neg hnd, add_zero]

private def divisibleSector (N : ℕ) : Finset (ℕ × ℕ) :=
  N.divisorsAntidiagonal.filter fun b => 3 ∣ b.2

private def residualSector (N : ℕ) : Finset (ℕ × ℕ) :=
  N.divisorsAntidiagonal.filter fun b => ¬ 3 ∣ b.2

private def partner (b : ℕ × ℕ) : ℕ × ℕ := (b.2/3,3*b.1)

private lemma partner_mem {N : ℕ} {b : ℕ × ℕ} (hb : b ∈ divisibleSector N) :
    partner b ∈ divisibleSector N := by
  obtain ⟨hb₀,h3⟩ := Finset.mem_filter.mp hb
  obtain ⟨hprod,hN⟩ := Nat.mem_divisorsAntidiagonal.mp hb₀
  apply Finset.mem_filter.mpr
  refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hN⟩,dvd_mul_right _ _⟩
  change b.2/3*(3*b.1)=N
  calc
    b.2/3*(3*b.1) = b.1*(3*(b.2/3)) := by ring
    _ = b.1*b.2 := by rw [Nat.mul_div_cancel' h3]
    _ = N := hprod

private lemma partner_involutive {N : ℕ} {b : ℕ × ℕ} (hb : b ∈ divisibleSector N) :
    partner (partner b) = b := by
  have h3 := (Finset.mem_filter.mp hb).2
  apply Prod.ext
  · change (3*b.1)/3=b.1
    omega
  · exact Nat.mul_div_cancel' h3

private lemma sign_partner {N : ℕ} {b : ℕ × ℕ} (hb : b ∈ divisibleSector N) :
    P b.1 b.2 = - M (partner b).1 (partner b).2 := by
  obtain ⟨hb₀,h3⟩ := Finset.mem_filter.mp hb
  have hpos : 0 < b.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hb₀)
  have hm := Nat.mul_div_cancel' h3
  have he : (-1 : ℤ)^b.2 = (-1 : ℤ)^(b.2/3) := by
    calc
      (-1 : ℤ)^b.2 = (-1 : ℤ)^(3*(b.2/3)) := by rw [hm]
      _ = _ := by rw [pow_mul]; norm_num
  have hsign : (-1 : ℤ)^(b.2-1) = -((-1 : ℤ)^(b.2/3)) := by
    rw [← he]
    nth_rw 2 [show b.2 = (b.2-1)+1 by omega]
    rw [pow_succ]
    ring
  simp only [P,M,partner]
  rw [hm,hsign,neg_mul]

private lemma divisible_sector_zero (N : ℕ) :
    (∑ b ∈ divisibleSector N, (P b.1 b.2+M b.1 b.2)) = 0 := by
  have hp : (∑ b ∈ divisibleSector N, P b.1 b.2) = ∑ b ∈ divisibleSector N, -(M b.1 b.2) := by
    apply Finset.sum_bij' (fun b _ => partner b) (fun b _ => partner b)
      (fun _ hb => partner_mem hb) (fun _ hb => partner_mem hb)
      (fun _ hb => partner_involutive hb) (fun _ hb => partner_involutive hb)
    intro b hb
    exact sign_partner hb
  rw [Finset.sum_add_distrib,hp,Finset.sum_neg_distrib,neg_add_cancel]

/-- All terms in the sector with quotient divisible by three cancel in pairs. -/
theorem residual_formula (N : ℕ) (hN : 0 < N) :
    a N = ∑ b ∈ residualSector N, (P b.1 b.2 + M b.1 b.2) := by
  rw [divisor_formula N hN, ← Nat.sum_divisorsAntidiagonal (fun d e => P d e + M d e)]
  rw [← Finset.sum_filter_add_sum_filter_not N.divisorsAntidiagonal (fun b => 3 ∣ b.2)]
  change (∑ b ∈ divisibleSector N, (P b.1 b.2 + M b.1 b.2)) +
    (∑ b ∈ residualSector N, (P b.1 b.2 + M b.1 b.2)) = _
  rw [divisible_sector_zero,zero_add]

end A268298Cancellation

theorem OMA.solution : OMA.R_oeis_a268298_R2.H1 := by
  unfold OMA.R_oeis_a268298_R2.H1
  exact A268298Cancellation.residual_formula
