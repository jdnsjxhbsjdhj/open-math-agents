import OMAReductions.R_oeis_a338567_R1_H2_R1_H1_R1

namespace OeisA338567H1Proof

open OMA.S_oeis_a338567

private def modPow (base exp m : ℕ) : ℕ :=
  if exp = 0 then 1 % m
  else
    let half := modPow base (exp / 2) m
    let sq := (half * half) % m
    if exp % 2 = 0 then sq else (sq * base) % m

private lemma modPow_eq (base exp m : ℕ) : modPow base exp m = base ^ exp % m := by
  induction exp using Nat.strong_induction_on with
  | h exp ih =>
    unfold modPow
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt : exp / 2 < exp := Nat.div_lt_self (by omega) (by decide)
      rw [ih (exp / 2) hlt]
      have hexp : exp = exp / 2 + exp / 2 := by omega
      conv_rhs => rw [hexp, pow_add]
      rw [Nat.mul_mod]
    · have hlt : exp / 2 < exp := Nat.div_lt_self (by omega) (by decide)
      rw [ih (exp / 2) hlt]
      have hexp : exp = exp / 2 + exp / 2 + 1 := by omega
      conv_rhs => rw [hexp, pow_succ, pow_add]
      rw [Nat.mul_mod, Nat.mul_mod (base ^ (exp / 2) * base ^ (exp / 2)), Nat.mod_mod,
        Nat.mul_mod (base ^ (exp / 2))]

private def isPrimeTrial (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    let rec loop (d : ℕ) (fuel : ℕ) : Bool :=
      match fuel with
      | 0 => true
      | fuel + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else loop (d + 1) fuel
    loop 2 (Nat.sqrt n + 1)

private lemma isPrimeTrial_loop_spec (n d fuel : ℕ) (hd : 2 ≤ d)
    (hfuel : Nat.sqrt n + 2 ≤ d + fuel)
    (hok : isPrimeTrial.loop n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro k hk hsq
    have hlt : Nat.sqrt n < k := by omega
    have := Nat.lt_of_le_of_lt (Nat.le_sqrt.mpr hsq) hlt
    omega
  | succ fuel ih =>
    unfold isPrimeTrial.loop at hok
    split_ifs at hok with hgt hdiv
    · intro k hk hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · intro k hk hsq hdvd
      by_cases hkeq : k = d
      · subst hkeq
        have h0 : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
        exact hdiv (beq_iff_eq.mpr h0)
      · exact ih (d + 1) (by omega) (by omega) hok k (by omega) hsq hdvd

private lemma prime_of_isPrimeTrial {n : ℕ} (h : isPrimeTrial n = true) : n.Prime := by
  unfold isPrimeTrial at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_lt'.mpr ⟨h.1, ?_⟩
  intro k hk2 hkn hdvd
  by_cases hsq : k * k ≤ n
  · exact isPrimeTrial_loop_spec n 2 (Nat.sqrt n + 1) (by decide) (by omega) h.2 k hk2 hsq hdvd
  · have hq : n / k ∣ n := Nat.div_dvd_of_dvd hdvd
    have hmul : k * (n / k) = n := Nat.mul_div_cancel' hdvd
    have hq2 : 2 ≤ n / k := by nlinarith
    have hqsq : (n / k) * (n / k) ≤ n := by nlinarith
    exact isPrimeTrial_loop_spec n 2 (Nat.sqrt n + 1) (by decide) (by omega) h.2 (n / k) hq2 hqsq hq

private def facProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (r, e) :: tl => r ^ e * facProd tl

private def checkPock (P a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let F := facProd fs
  decide (2 ≤ P) &&
  decide (P < F * F) &&
  decide ((P - 1) % F == 0) &&
  decide (modPow a (P - 1) P == 1) &&
  fs.Pairwise (fun x y => decide (x.1 < y.1)) &&
  fs.all (fun re =>
    let r := re.1
    isPrimeTrial r &&
    decide (1 ≤ modPow a ((P - 1) / r) P) &&
    decide (Nat.gcd (modPow a ((P - 1) / r) P - 1) P == 1))

private lemma coprime_facProd {r : ℕ} (hr : r.Prime) {fs : List (ℕ × ℕ)}
    (hlt : ∀ x ∈ fs, r < x.1) (hp : ∀ x ∈ fs, x.1.Prime) :
    Nat.Coprime r (facProd fs) := by
  induction fs with
  | nil => simp [facProd]
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    simp only [facProd]
    have hq : q.Prime := hp (q, e) List.mem_cons_self
    have hne : r ≠ q := Nat.ne_of_lt (hlt (q, e) List.mem_cons_self)
    have hcop1 : Nat.Coprime r (q ^ e) := ((Nat.coprime_primes hr hq).mpr hne).pow_right e
    have hcop2 : Nat.Coprime r (facProd tl) :=
      ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
         (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    exact hcop1.mul_right hcop2

private lemma facProd_dvd_of_pow_dvd {n : ℕ} {fs : List (ℕ × ℕ)}
    (hpw : fs.Pairwise (fun x y => x.1 < y.1))
    (hp : ∀ x ∈ fs, x.1.Prime)
    (hdvd : ∀ x ∈ fs, x.1 ^ x.2 ∣ n) :
    facProd fs ∣ n := by
  induction fs with
  | nil => simp [facProd]
  | cons hd tl ih =>
    rcases hd with ⟨r, e⟩
    simp only [facProd]
    rw [List.pairwise_cons] at hpw
    have hr : r.Prime := hp (r, e) List.mem_cons_self
    have h1 : r ^ e ∣ n := hdvd (r, e) List.mem_cons_self
    have h2 : facProd tl ∣ n := ih hpw.2
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hdvd x (List.mem_cons_of_mem _ hx))
    have hcop : Nat.Coprime (r ^ e) (facProd tl) :=
      (coprime_facProd hr hpw.1 (fun x hx => hp x (List.mem_cons_of_mem _ hx))).pow_left e
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

private lemma prime_of_checkPock {P a : ℕ} {fs : List (ℕ × ℕ)}
    (h : checkPock P a fs = true) : P.Prime := by
  unfold checkPock at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hP2, hFsq⟩, hFdvd_mod⟩, haPow⟩, hpw_b⟩, hall⟩ := h
  set F := facProd fs
  have hFdvd : F ∣ P - 1 := Nat.dvd_of_mod_eq_zero hFdvd_mod
  have hP1_pos : 0 < P - 1 := by omega
  have hprimes : ∀ x ∈ fs, x.1.Prime := by
    intro x hx
    exact prime_of_isPrimeTrial (hall x hx).1.1
  have hF_dvd_p : ∀ p : ℕ, p.Prime → p ∣ P → F ∣ p - 1 := by
    intro p hp hpP
    have : Fact p.Prime := ⟨hp⟩
    have huPow : (a : ZMod p) ^ (P - 1) = 1 := by
      rw [modPow_eq] at haPow
      have hmod : a ^ (P - 1) ≡ 1 [MOD P] := by
        change a ^ (P - 1) % P = 1 % P
        rw [haPow, Nat.mod_eq_of_lt (by omega)]
      have hmodp : a ^ (P - 1) ≡ 1 [MOD p] := hmod.of_dvd hpP
      have hz := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmodp
      simpa [Nat.cast_pow] using hz
    have hu_ne : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at huPow
      exact zero_ne_one huPow
    have hord_dvd_P1 : orderOf (a : ZMod p) ∣ P - 1 := orderOf_dvd_of_pow_eq_one huPow
    have hord_dvd_p1 : orderOf (a : ZMod p) ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu_ne)
    refine dvd_trans ?_ hord_dvd_p1
    refine facProd_dvd_of_pow_dvd hpw_b hprimes ?_
    intro x hx
    rcases x with ⟨r, e⟩
    have hr : r.Prime := hprimes (r, e) hx
    have hre_dvd_F : r ^ e ∣ F := by
      have aux : ∀ l : List (ℕ × ℕ), (r, e) ∈ l → r ^ e ∣ facProd l := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons hd tl ihl =>
          rcases hd with ⟨q, f⟩
          simp only [facProd]
          rcases List.mem_cons.mp hl with heq | htl
          · injection heq with hrq hef
            subst hrq; subst hef
            exact dvd_mul_right _ _
          · exact dvd_mul_of_dvd_right (ihl htl) _
      exact aux fs hx
    have hre_dvd_P1 : r ^ e ∣ P - 1 := dvd_trans hre_dvd_F hFdvd
    have hnot_dvd : ¬ orderOf (a : ZMod p) ∣ (P - 1) / r := by
      intro hdvd
      have hpow1 : (a : ZMod p) ^ ((P - 1) / r) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hdvd
      have hsub := (hall (r, e) hx).1.2
      have hgcd := (hall (r, e) hx).2
      set m := modPow a ((P - 1) / r) P
      have hm_eq : m = a ^ ((P - 1) / r) % P := modPow_eq a ((P - 1) / r) P
      have hm_cast : (m : ZMod p) = 1 := by
        have hmod : m ≡ a ^ ((P - 1) / r) [MOD P] := by
          change m % P = a ^ ((P - 1) / r) % P
          rw [hm_eq, Nat.mod_mod]
        have hmodp := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hmod.of_dvd hpP)
        simpa [Nat.cast_pow, hpow1] using hmodp
      have hp_dvd_m1 : p ∣ m - 1 := by
        have hz : ((m - 1 : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub hsub, hm_cast, Nat.cast_one, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ p).mp hz
      have hp_dvd_gcd : p ∣ Nat.gcd (m - 1) P := Nat.dvd_gcd hp_dvd_m1 hpP
      rw [hgcd] at hp_dvd_gcd
      exact hp.ne_one (Nat.dvd_one.mp hp_dvd_gcd)
    have hord_ne : orderOf (a : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hord_dvd_P1
      omega
    have hle_fac : e ≤ (orderOf (a : ZMod p)).factorization r := by
      by_contra hlt
      have hfac_P1 : e ≤ (P - 1).factorization r :=
        (hr.pow_dvd_iff_le_factorization (by omega)).mp hre_dvd_P1
      have hdiv_ne : (P - 1) / r ≠ 0 := by
        have hr_le : r ≤ P - 1 := by
          have : r ∣ P - 1 := by
            rcases Nat.eq_zero_or_pos e with rfl | he
            · omega
            · exact dvd_trans (dvd_pow_self r (by omega)) hre_dvd_P1
          exact Nat.le_of_dvd hP1_pos this
        exact (Nat.div_pos hr_le hr.pos).ne'
      have hle_all : (orderOf (a : ZMod p)).factorization ≤ ((P - 1) / r).factorization := by
        intro q
        have h1 : (orderOf (a : ZMod p)).factorization q ≤ (P - 1).factorization q :=
          (Nat.factorization_le_iff_dvd hord_ne (by omega)).mpr hord_dvd_P1 q
        have hrr : r ∣ P - 1 := by
          rcases Nat.eq_zero_or_pos e with rfl | he
          · omega
          · exact dvd_trans (dvd_pow_self r (by omega)) hre_dvd_P1
        have hmul : (P - 1) / r * r = P - 1 := Nat.div_mul_cancel hrr
        have hfac_mul : (P - 1).factorization q = ((P - 1) / r).factorization q + r.factorization q := by
          conv_lhs => rw [← hmul]
          rw [Nat.factorization_mul hdiv_ne hr.ne_zero, Finsupp.add_apply]
        by_cases hqr : q = r
        · subst hqr
          rw [hr.factorization_self] at hfac_mul
          omega
        · rw [hr.factorization, Finsupp.single_apply, if_neg (Ne.symm hqr), add_zero] at hfac_mul
          omega
      exact hnot_dvd ((Nat.factorization_le_iff_dvd hord_ne hdiv_ne).mp hle_all)
    exact (hr.pow_dvd_iff_le_factorization hord_ne).mpr hle_fac
  by_contra hnp
  have hp : P.minFac.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ P.minFac := hp.two_le
  have hpP : P.minFac ∣ P := Nat.minFac_dvd P
  have hsq : P.minFac ^ 2 ≤ P := Nat.minFac_sq_le_self (by omega) hnp
  have hF_dvd := hF_dvd_p P.minFac hp hpP
  have hF_le : F ≤ P.minFac - 1 := Nat.le_of_dvd (by omega) hF_dvd
  have hF_lt : F < P.minFac := by omega
  nlinarith

private lemma cert_P :
    checkPock 18361375334787048373 2 [(2, 2), (3, 3), (101, 1), (311, 1), (2087, 1)] = true := by
  decide +kernel

private lemma prime_P : (18361375334787048373 : ℕ).Prime :=
  prime_of_checkPock cert_P

theorem main : OMA.R_oeis_a338567_R1_H2_R1_H1_R1.H1 := by
  intro p hlo hhi _ _
  have hle : nextPrime p ≤ 18361375334787048373 := by
    unfold nextPrime
    exact Nat.sInf_le ⟨by omega, prime_P⟩
  have hsqrt : 4285017541 ≤ Nat.sqrt p := by
    refine Nat.le_sqrt.mpr ?_
    omega
  omega

end OeisA338567H1Proof

theorem OMA.solution : OMA.R_oeis_a338567_R1_H2_R1_H1_R1.H1 :=
  OeisA338567H1Proof.main
