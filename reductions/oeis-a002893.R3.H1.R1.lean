import OMAReductions.R_oeis_a002893_R3

/-!
# A high-valuation exclusion for the Barrucand reciprocal root

At odd degree, writing k = v₂(n−1), an integral scaled root must lie in
the residue class 2−n modulo 2^(3k−3). This removes every degree where
the interval for the root cannot meet that residue class.
-/

namespace OMA.R_oeis_a002893_R3_H1_R1
open scoped BigOperators

private theorem central_shift (n j : ℕ) (hj : j ≤ n) :
    2^j * (n-j).centralBinom * (∏ r ∈ Finset.range j, (2*(n-r)-1)) =
    n.centralBinom * n.descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ n := by omega
    have hsub : n-j = (n-(j+1))+1 := by omega
    have hlin : 2*(n-j)-1=2*(n-(j+1))+1 := by omega
    have hstep : (n-j)*(n-j).centralBinom =
        2*(2*(n-j)-1)*(n-(j+1)).centralBinom := by
      rw [hlin,hsub]
      exact Nat.succ_mul_centralBinom_succ _
    rw [Finset.prod_range_succ, Nat.descFactorial_succ, pow_succ]
    calc
      2^j*2*(n-(j+1)).centralBinom*
          ((∏ r ∈ Finset.range j, (2*(n-r)-1))*(2*(n-j)-1)) =
          2^j*(2*(2*(n-j)-1)*(n-(j+1)).centralBinom)*
            (∏ r ∈ Finset.range j, (2*(n-r)-1)) := by ring
      _ = (n-j)*(2^j*(n-j).centralBinom)*
            (∏ r ∈ Finset.range j, (2*(n-r)-1)) := by rw [← hstep]; ring
      _ = n.centralBinom*((n-j)*n.descFactorial j) := by
        rw [show (n-j)*(2^j*(n-j).centralBinom)*(∏ r ∈ Finset.range j, (2*(n-r)-1)) =
          (n-j)*((2^j*(n-j).centralBinom)*(∏ r ∈ Finset.range j, (2*(n-r)-1))) by ring, ih hj']; ring

private theorem normalized_coeff_identity (n j : ℕ) (hj : j ≤ n) :
    (2^j * (n.choose (n-j))^2 * (n-j).centralBinom) *
      (∏ r ∈ Finset.range j, (2*(n-r)-1)) =
    n.centralBinom * ((n.choose j)^2 * n.descFactorial j) := by
  rw [Nat.choose_symm hj]
  calc
    2^j*(n.choose j)^2*(n-j).centralBinom*
      (∏ r ∈ Finset.range j, (2*(n-r)-1)) =
      (n.choose j)^2*(2^j*(n-j).centralBinom*
        (∏ r ∈ Finset.range j, (2*(n-r)-1))) := by ring
    _ = _ := by rw [central_shift n j hj]; ring

private theorem odd_product (n j : ℕ) (hj : j ≤ n) :
    Odd (∏ r ∈ Finset.range j, (2*(n-r)-1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ]
    exact (ih (by omega)).mul (show Odd (2*(n-j)-1) from ⟨n-j-1, by omega⟩)

private theorem normalized_coeff_v2 (n j : ℕ) (hj : j ≤ n) :
    padicValNat 2 (2^j * (n.choose (n-j))^2 * (n-j).centralBinom) =
    padicValNat 2 n.centralBinom + 2 * padicValNat 2 (n.choose j) +
      padicValNat 2 (n.descFactorial j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd := normalized_coeff_identity n j hj
  have op := odd_product n j hj
  have hop : (∏ r ∈ Finset.range j, (2*(n-r)-1)) ≠ 0 := by
    intro h
    rw [h] at op
    exact (by decide : ¬ Odd (0:ℕ)) op
  have hodd : padicValNat 2 (∏ r ∈ Finset.range j, (2*(n-r)-1)) = 0 := by
    by_contra h
    have hv := (dvd_iff_padicValNat_ne_zero hop).2 h
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := hv
    omega
  have hleft : 2^j * (n.choose (n-j))^2 * (n-j).centralBinom ≠ 0 := by
    have hp := Nat.choose_pos (Nat.sub_le n j)
    have hc := Nat.centralBinom_pos (n-j)
    positivity
  have hn0 := (Nat.centralBinom_pos n).ne'
  have hj0 := (Nat.choose_pos hj).ne'
  have hdesc := (Nat.descFactorial_pos.mpr hj).ne'
  have hel := congrArg (padicValNat 2) hd
  rw [padicValNat.mul hleft hop, hodd, add_zero,
    padicValNat.mul hn0 (mul_ne_zero (pow_ne_zero _ hj0) hdesc),
    padicValNat.mul (pow_ne_zero _ hj0) hdesc, padicValNat.pow (n.choose j) 2] at hel
  omega



private theorem two_power_factorial (v : ℕ) :
    padicValNat 2 ((2^v : ℕ).factorial) = 2^v-1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',padicValNat_factorial_mul,ih]
    have h : 0 < (2:ℕ)^k := by positivity
    omega

private theorem exponential_budget (v : ℕ) :
    3*v ≤ (2:ℕ)^v + 2 := by
  induction v with
  | zero => decide
  | succ v ih =>
    by_cases hv : v < 2
    · interval_cases v <;> decide
    · have hp : 4 ≤ (2:ℕ)^v := by
        exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
          (by omega : 2 ≤ v)
      rw [pow_succ']
      omega

private theorem valuation_mono {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) :
    padicValNat 2 a ≤ padicValNat 2 b := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hb).1 (dvd_trans pow_padicValNat_dvd hd)

private theorem choose_two_link (n j : ℕ) :
    (n+2).choose (j+2)*(j+2)*(j+1) =
      (n+2)*(n+1)*(n.choose j) := by
  calc
    (n+2).choose (j+2)*(j+2)*(j+1) =
        ((n+2)*((n+1).choose (j+1)))*(j+1) := by
        rw [Nat.add_one_mul_choose_eq (n+1) (j+1)]
    _ = (n+2)*(((n+1).choose (j+1))*(j+1)) := by ring
    _ = _ := by rw [← Nat.add_one_mul_choose_eq n j]; ring

private theorem higher_coeff_v2 {n j k : ℕ} (hn : 2 ≤ n) (hj : 2 ≤ j) (hjn : j ≤ n)
    (hk : k ≤ padicValNat 2 (n-1)) :
    padicValNat 2 n.centralBinom + (3*k-3) ≤
    padicValNat 2 (2^j * (n.choose (n-j))^2 * (n-j).centralBinom) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let v := padicValNat 2 (j*(j-1))
  have hje : j-1 ≠ 0 := by omega
  have hjp : j ≠ 0 := by omega
  have hvpow : 2^v ≤ j := by
    have hdiv : 2^v ∣ j*(j-1) := pow_padicValNat_dvd
    rcases (Nat.even_or_odd j) with ⟨c,hc⟩ | ⟨c,hc⟩
    · have hodd : ¬2 ∣ j-1 := by
        rintro ⟨b,hb⟩
        omega
      have hz : v = padicValNat 2 j := by
        simp [v,padicValNat.mul hjp hje,padicValNat.eq_zero_of_not_dvd hodd]
      exact Nat.le_of_dvd (by omega) (hz ▸ (pow_padicValNat_dvd : 2^(padicValNat 2 j) ∣ j))
    · have hodd : ¬2 ∣ j := by
        rintro ⟨b,hb⟩
        omega
      have hz : v = padicValNat 2 (j-1) := by
        simp [v,padicValNat.mul hjp hje,padicValNat.eq_zero_of_not_dvd hodd]
      exact le_trans (Nat.le_of_dvd (by omega)
        (hz ▸ (pow_padicValNat_dvd : 2^(padicValNat 2 (j-1)) ∣ j-1))) (Nat.sub_le _ _)
  have hbudget : 3*v ≤ padicValNat 2 j.factorial + 3 := by
    have hf := valuation_mono (Nat.factorial_ne_zero j) (Nat.factorial_dvd_factorial hvpow)
    rw [two_power_factorial] at hf
    have hh := exponential_budget v
    have hp : 0 < (2:ℕ)^v := by positivity
    omega
  have hlink : (n.choose j)*(j*(j-1)) = n*(n-1)*((n-2).choose (j-2)) := by
    have h := choose_two_link (n-2) (j-2)
    rwa [show n-2+2=n by omega, show n-2+1=n-1 by omega, show j-2+2=j by omega,
      show j-2+1=j-1 by omega, mul_assoc _ j (j-1)] at h
  have hn' : n ≠ 0 := by omega
  have hn'' : n-1 ≠ 0 := by omega
  have hnp : n*(n-1) ≠ 0 := mul_ne_zero hn' hn''
  have hc := (Nat.choose_pos hjn).ne'
  have hcc := (Nat.choose_pos (show j-2 ≤ n-2 by omega)).ne'
  have hval := congrArg (padicValNat 2) hlink
  rw [padicValNat.mul hc (mul_ne_zero hjp hje),
      padicValNat.mul hnp hcc, padicValNat.mul hn' hn''] at hval
  change padicValNat 2 (n.choose j) + v = _ at hval
  have hdf := congrArg (padicValNat 2) (Nat.descFactorial_eq_factorial_mul_choose n j)
  rw [padicValNat.mul (Nat.factorial_ne_zero j) hc] at hdf
  rw [normalized_coeff_v2 n j hjn, hdf]
  omega

private theorem linear (n : ℕ) (hn : 2 < n) :
    let a (j : ℕ) : ℕ := 2^j * (n.choose (n-j))^2 * (n-j).centralBinom
    (2*(n : ℤ)-1) * (a 1 : ℤ) = n^3 * (n.centralBinom : ℤ) := by
  intro a
  have hh := normalized_coeff_identity n 1 (by omega)
  change a 1 * (∏ r ∈ Finset.range 1, (2*(n-r)-1)) = _ at hh
  simp only [Finset.prod_range_one, Nat.sub_zero, Nat.choose_one_right, Nat.descFactorial_one] at hh
  have ht : 1 ≤ 2*n := by omega
  have he := congrArg (fun m : ℕ => (m : ℤ)) hh
  push_cast [Nat.cast_sub ht] at he
  linear_combination he

private theorem cancel_central {n L : ℕ} {z : ℤ}
    (h : (2:ℤ)^(padicValNat 2 n.centralBinom + L) ∣ (n.centralBinom : ℤ)*z) :
    (2:ℤ)^L ∣ z := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hz : z=0
  · simp [hz]
  have hNat := Int.natAbs_dvd_natAbs.mpr h
  simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at hNat
  change (2:ℕ)^(padicValNat 2 n.centralBinom + L) ∣ n.centralBinom*z.natAbs at hNat
  have hc := (Nat.centralBinom_pos n).ne'
  have habs : z.natAbs ≠ 0 := by simpa using hz
  have hval := (padicValNat_dvd_iff_le (mul_ne_zero hc habs)).1 hNat
  rw [padicValNat.mul hc habs] at hval
  have ho : (2:ℕ)^L ∣ z.natAbs := (padicValNat_dvd_iff_le habs).2 (by omega)
  apply Int.natAbs_dvd_natAbs.mp
  simpa using ho

private theorem root_forces_residue {n u k : ℕ} (hn : 2 < n) (hOdd : Odd n)
    (hk : k ≤ padicValNat 2 (n-1)) (hz : (∑ j ∈ Finset.range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j) = 0) :
    2^(3*k-3) ∣ u+n-2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let a (j : ℕ) : ℕ := 2^j * (n.choose (n-j))^2 * (n-j).centralBinom
  change (∑ j ∈ Finset.range (n+1), (a j : ℤ) * (-(u:ℤ))^j) = 0 at hz
  let L := 3*k-3
  let q := padicValNat 2 n.centralBinom
  have hhd : ∀ j ∈ Finset.Ico 2 (n+1), (2:ℤ)^(q+L) ∣ (a j : ℤ) * (-(u : ℤ))^j := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have hp := Nat.choose_pos (Nat.sub_le n j)
    have hc := Nat.centralBinom_pos (n-j)
    have hna : a j ≠ 0 := by unfold a; positivity
    have hd : (2:ℕ)^(q+L) ∣ a j :=
      (padicValNat_dvd_iff_le hna).2 (higher_coeff_v2 (by omega) hj'.1 (by omega) hk)
    exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _
  have htail : (2:ℤ)^(q+L) ∣ ∑ j ∈ Finset.Ico 2 (n+1), (a j : ℤ) * (-(u : ℤ))^j :=
    Finset.dvd_sum hhd
  have hsplit : (∑ j ∈ Finset.range (n+1), (a j : ℤ) * (-(u:ℤ))^j) = (n.centralBinom : ℤ) - (a 1 : ℤ)*u +
      ∑ j ∈ Finset.Ico 2 (n+1), (a j : ℤ) * (-(u : ℤ))^j := by
    rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ n+1 by omega)]
    simp [Finset.sum_range_succ, a, sub_eq_add_neg]
  have hlin : (2:ℤ)^(q+L) ∣ (n.centralBinom : ℤ) - (a 1 : ℤ)*u := by
    have he : (n.centralBinom : ℤ) - (a 1 : ℤ)*u =
        -(∑ j ∈ Finset.Ico 2 (n+1), (a j : ℤ) * (-(u : ℤ))^j) := by
      rw [hsplit] at hz
      linarith
    rw [he]
    exact dvd_neg.mpr htail
  have hm : (2:ℤ)^(q+L) ∣ (n.centralBinom : ℤ) * (2*n-1 - (n:ℤ)^3*u) := by
    have he : (n.centralBinom : ℤ) * (2*n-1 - (n:ℤ)^3*u) =
        (2*(n:ℤ)-1)*((n.centralBinom : ℤ) - (a 1 : ℤ)*u) := by
      have hlinear : (2*(n:ℤ)-1)*(a 1 : ℤ) = (n:ℤ)^3*(n.centralBinom : ℤ) := linear n hn
      linear_combination (u:ℤ) * hlinear
    rw [he]
    exact dvd_mul_of_dvd_right hlin _
  have hd := cancel_central hm
  have hpow : (2:ℕ)^k ∣ n-1 := (padicValNat_dvd_iff_le (by omega : n-1 ≠ 0)).2 hk
  have hpowZ : (2:ℤ)^k ∣ (n:ℤ)-1 := by
    have hZ : (2:ℤ)^k ∣ ((n-1:ℕ):ℤ) := by exact_mod_cast hpow
    simpa only [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] using hZ
  have hcub : (2:ℤ)^L ∣ ((n:ℤ)-1)^3 := by
    apply dvd_trans (pow_dvd_pow (2:ℤ) (show L ≤ k*3 by dsimp [L]; omega))
    simpa [pow_mul] using pow_dvd_pow_of_dvd hpowZ 3
  have hoff : (2:ℤ)^L ∣ (2*(n:ℤ)-1) - (n:ℤ)^3*(2-n) := by
    rw [show (2*(n:ℤ)-1) - (n:ℤ)^3*(2-n) = ((n:ℤ)-1)^3 * ((n:ℤ)+1) by ring]
    exact dvd_mul_of_dvd_left hcub _
  have hh : (2:ℤ)^L ∣ (n:ℤ)^3 * ((u:ℤ)+n-2) := by
    rw [show (n:ℤ)^3 * ((u:ℤ)+n-2) =
         ((2*(n:ℤ)-1) - (n:ℤ)^3*(2-n)) -
         (2*(n:ℤ)-1 - (n:ℤ)^3*u) by ring]
    exact dvd_sub hoff hd
  have hhN := Int.natAbs_dvd_natAbs.mpr hh
  simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at hhN
  have hpos : 0 < (u+n-2:ℕ) := by omega
  have hant : ((u:ℤ)+(n:ℤ)-2).natAbs = u+n-2 := by
    have eq : ((u:ℤ)+(n:ℤ)-2) = ((u+n-2:ℕ):ℤ) := by
      push_cast [Nat.cast_sub (show 2 ≤ u+n by omega)]
      ring
    simp [eq]
  change (2:ℕ)^L ∣ n^3 * ((u:ℤ)+(n:ℤ)-2).natAbs at hhN
  rw [hant] at hhN
  have hvn : padicValNat 2 n = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rintro ⟨m, hm⟩
    obtain ⟨c,hc⟩ := hOdd
    omega
  have n0 : n ≠ 0 := by omega
  have hv := (padicValNat_dvd_iff_le (mul_ne_zero (pow_ne_zero 3 n0) hpos.ne')).1 hhN
  rw [padicValNat.mul (pow_ne_zero 3 n0) hpos.ne', padicValNat.pow n 3, hvn] at hv
  exact (padicValNat_dvd_iff_le hpos.ne').2 (by omega)

/-- The low-valuation degrees, for which the cubic modulus is small. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → padicValNat 2 (n-1) ≤ 3 →
    let S (u : ℕ) : ℤ := ∑ j ∈ Finset.range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j
    let M : ℤ := 2^(padicValNat 2 n.centralBinom + Nat.log 2 (n^2) + 1)
    S (Nat.findGreatest (fun u => 2*u ∣ n.centralBinom ∧ M ∣ S u) (n^2)) ≠ 0

/-- The remaining high-valuation degrees, only when the congruence selects
an argument whose offset is a positive multiple of the cubic modulus. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → 4 ≤ padicValNat 2 (n-1) →
    let S (u : ℕ) : ℤ := ∑ j ∈ Finset.range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j
    let M : ℤ := 2^(padicValNat 2 n.centralBinom + Nat.log 2 (n^2) + 1)
    let u := Nat.findGreatest (fun u => 2*u ∣ n.centralBinom ∧ M ∣ S u) (n^2)
    2^(3*padicValNat 2 (n-1)-3) ≤ n^2+n-2 →
    2^(3*padicValNat 2 (n-1)-3) ∣ u+n-2 →
    S u ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a002893_R3.H1 := by
  intro h1 h2 n hn ho
  by_cases hv : padicValNat 2 (n-1) ≤ 3
  · exact h1 n hn ho hv
  · let S (u : ℕ) : ℤ := ∑ j ∈ Finset.range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j
    let M : ℤ := 2^(padicValNat 2 n.centralBinom + Nat.log 2 (n^2) + 1)
    let u := Nat.findGreatest (fun u => 2*u ∣ n.centralBinom ∧ M ∣ S u) (n^2)
    change S u ≠ 0
    intro hz
    have hn' : 2 < n := by
      obtain ⟨r,hr⟩ := ho
      omega
    have hd := root_forces_residue hn' ho (le_refl (padicValNat 2 (n-1))) hz
    have hu : u ≤ n^2 := Nat.findGreatest_le _
    have hb : 2^(3*padicValNat 2 (n-1)-3) ≤ n^2+n-2 :=
      (Nat.le_of_dvd (by omega : 0 < u+n-2) hd).trans (by omega)
    exact h2 n hn ho (by omega) hb hd hz

end OMA.R_oeis_a002893_R3_H1_R1

