import OMAReductions.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

namespace OeisA284760Proof

private def powModTR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _, _ => acc
  | fuel + 1, b, acc, e, m =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      let b' := (b * b) % m
      powModTR fuel b' acc' (e / 2) m

private lemma powModTR_eq :
    ∀ (fuel b acc e m : ℕ), e < 2 ^ fuel →
      powModTR fuel b acc e m % m = (acc * b ^ e) % m
  | 0, _, acc, e, m, h => by
    have he : e = 0 := by omega
    subst he
    simp [powModTR]
  | fuel + 1, b, acc, e, m, h => by
    unfold powModTR
    by_cases he : e = 0
    · subst he; simp
    · have he_b : (e == 0) = false := beq_false_of_ne he
      simp only [he_b, Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModTR_eq fuel _ _ (e / 2) m hdiv]
      by_cases hmod : e % 2 = 1
      · have hmod_b : (e % 2 == 1) = true := beq_iff_eq.mpr hmod
        simp only [hmod_b, ↓reduceIte]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        rw [← sq, ← pow_mul, mul_assoc, ← pow_succ']
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [heq]
      · have hmod_b : (e % 2 == 1) = false := beq_false_of_ne hmod
        simp only [hmod_b, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        rw [← sq, ← pow_mul]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

private def sumPowMod : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | n + 1, e, m => (sumPowMod n e m + powModTR 10 n 1 e m) % m

private lemma sumPowMod_eq (e m : ℕ) (he : e < 2 ^ 10) :
    ∀ n : ℕ, 1 ≤ n → sumPowMod n e m % m = (∑ i ∈ Finset.Ico 1 n, i ^ e) % m
  | 0, hn => by omega
  | 1, _ => by simp [sumPowMod]
  | n + 2, _ => by
    have ih := sumPowMod_eq e m he (n + 1) (by omega)
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
    simp only [sumPowMod]
    rw [Nat.mod_mod, Nat.add_mod, ih, powModTR_eq 10 (n + 1) 1 e m he, one_mul, ← Nat.add_mod]

private def minFacAux : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | fuel + 1, n, d =>
    if d * d > n then n
    else if n % d == 0 then d
    else minFacAux fuel n (d + 1)

private def isOkN (n : ℕ) : Bool :=
  if n < 7 || n % 2 == 0 then true
  else
    let p := minFacAux 20 n 2
    if p == n || n % (p * p) == 0 || p < 5 ||
       (n - 3) % (p - 1) == 0 || (n - 5) % (p - 1) == 0 then true
    else sumPowMod n (n - 2) (p ^ 4) != 0

private def allOk : Bool := (List.range 308).all isOkN

private theorem allOk_true : allOk = true := by decide +kernel

private lemma minFacAux_eq_minFac :
    ∀ (fuel n d : ℕ), 2 ≤ n → 2 ≤ d → d ≤ n.minFac → n < (d + fuel) * (d + fuel) →
      minFacAux fuel n d = n.minFac
  | 0, n, d, hn, hd, hle, hlt => by
    simp only [Nat.add_zero] at hlt
    unfold minFacAux
    by_contra hne
    have hnp : ¬ n.Prime := by
      intro hp
      exact hne hp.minFac_eq.symm
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  | fuel + 1, n, d, hn, hd, hle, hlt => by
    unfold minFacAux
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte]
      by_contra hne
      have hnp : ¬ n.Prime := by
        intro hp
        exact hne hp.minFac_eq.symm
      have hsq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      nlinarith
    · simp only [hgt, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · have hb : (n % d == 0) = true := beq_iff_eq.mpr hdvd
        simp only [hb, ↓reduceIte]
        have hle2 : n.minFac ≤ d := Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero hdvd)
        omega
      · have hb : (n % d == 0) = false := beq_false_of_ne hdvd
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have hlt_mf : d < n.minFac := by
          rcases eq_or_lt_of_le hle with rfl | hlt'
          · exact absurd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)) hdvd
          · exact hlt'
        have hadd : d + 1 + fuel = d + (fuel + 1) := by omega
        exact minFacAux_eq_minFac fuel n (d + 1) hn (by omega) (by omega) (by rwa [hadd])

end OeisA284760Proof

theorem OMA.solution : OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi hodd hnp hsq _ hp hbern
  have h4 := (OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1.quartic_zero_iff_bernoulli_num n hlo hodd).mpr ⟨hp, hbern⟩
  set p := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_ne : p ≠ n := fun heq => hnp (heq ▸ hp_prime)
  have hp_sq_ndvd : ¬ p * p ∣ n := fun hd => hp_prime.not_isUnit (hsq p hd)
  obtain ⟨hp5, hnd3, hnd5⟩ := hp p hp_prime hp_dvd
  have hmf : OeisA284760Proof.minFacAux 20 n 2 = p :=
    OeisA284760Proof.minFacAux_eq_minFac 20 n 2 (by omega) le_rfl hp_prime.two_le (by omega)
  have hspec := (List.all_eq_true.mp OeisA284760Proof.allOk_true) n (List.mem_range.mpr (by omega))
  unfold OeisA284760Proof.isOkN at hspec
  have h1 : (n < 7 || n % 2 == 0) = false := by
    have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
    simp [show ¬ n < 7 by omega, show n % 2 ≠ 0 by omega]
  rw [h1] at hspec
  simp only [Bool.false_eq_true, ↓reduceIte, hmf] at hspec
  have h2 : (p == n || n % (p * p) == 0 || p < 5 ||
      (n - 3) % (p - 1) == 0 || (n - 5) % (p - 1) == 0) = false := by
    have hm1 : n % (p * p) ≠ 0 := fun h0 => hp_sq_ndvd (Nat.dvd_of_mod_eq_zero h0)
    have hm2 : (n - 3) % (p - 1) ≠ 0 := fun h0 => hnd3 (Nat.dvd_of_mod_eq_zero h0)
    have hm3 : (n - 5) % (p - 1) ≠ 0 := fun h0 => hnd5 (Nat.dvd_of_mod_eq_zero h0)
    simp [hp_ne, hm1, show ¬ p < 5 by omega, hm2, hm3]
  rw [h2] at hspec
  simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hspec
  have hp4_dvd : p ^ 4 ∣ ∑ i ∈ Finset.Ico 1 n, i ^ (n - 2) :=
    dvd_trans (pow_dvd_pow_of_dvd hp_dvd 4) h4
  have hmod0 : (∑ i ∈ Finset.Ico 1 n, i ^ (n - 2)) % p ^ 4 = 0 :=
    Nat.mod_eq_zero_of_dvd hp4_dvd
  have hsum_eq := OeisA284760Proof.sumPowMod_eq (n - 2) (p ^ 4) (by omega) n (by omega)
  rw [hmod0] at hsum_eq
  have hlt_sum : OeisA284760Proof.sumPowMod n (n - 2) (p ^ 4) < p ^ 4 := by
    rcases n with _ | _ | k
    · omega
    · omega
    · unfold OeisA284760Proof.sumPowMod
      exact Nat.mod_lt _ (by positivity)
  rw [Nat.mod_eq_of_lt hlt_sum] at hsum_eq
  exact hspec hsum_eq
