import OMAReductions.R_OeisA167604_conjecture_R1_H2_R1_H1_R1

namespace OeisA167604H1Proof

open OeisA167604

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
    · subst h0
      simp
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

private lemma divisors_330 :
    (330 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 11, 15, 22, 30, 33, 55, 66, 110, 165, 330} := by
  decide

private lemma product_4 : product 4 = 330 := by
  change product 3 * a 4 = 330
  have h3 : product 3 = product 2 * a 3 := rfl
  have h2 : product 2 = product 1 * a 2 := rfl
  have h1 : product 1 = product 0 * a 1 := rfl
  have h0 : product 0 = 1 := rfl
  rw [h3, h2, h1, h0, a_1, a_2, a_3, a_4]

private lemma a_5 : a 5 = 37 := by
  change next (product 4) = 37
  rw [product_4]
  unfold next
  set P := ∏ d ∈ (330 : ℕ).divisors, (d + 330 / d)
  have h15 : 15 ∈ (330 : ℕ).divisors := by rw [divisors_330]; decide
  have h37_dvd : 37 ∣ P := by
    have h := Finset.dvd_prod_of_mem (fun d => d + 330 / d) h15
    simpa using h
  have hP_pos : 0 < P := by
    refine Finset.prod_pos ?_
    intro d hd
    have hdp : 0 < d := Nat.pos_of_mem_divisors hd
    exact Nat.add_pos_left hdp _
  have hP_ne1 : P ≠ 1 := by
    intro h1
    rw [h1] at h37_dvd
    omega
  have hq_prime : P.minFac.Prime := Nat.minFac_prime hP_ne1
  have hq_dvd : P.minFac ∣ P := Nat.minFac_dvd P
  have hq_le : P.minFac ≤ 37 := Nat.minFac_le_of_dvd (by decide) h37_dvd
  have hno_small : ∀ q : ℕ, q < 37 → q.Prime → ¬ q ∣ P := by
    intro q hqlt hqp hqdvd
    obtain ⟨d, hd, hqd⟩ := hqp.prime.dvd_finsetProd_iff _ |>.mp hqdvd
    rw [divisors_330] at hd
    have hchk : ∀ q' < 37, ∀ d' ∈ ({1, 2, 3, 5, 6, 10, 11, 15, 22, 30, 33, 55, 66, 110, 165, 330} : Finset ℕ),
        2 ≤ q' → (d' + 330 / d') % q' ≠ 0 := by
      decide +kernel
    exact hchk q hqlt d hd hqp.two_le (Nat.mod_eq_zero_of_dvd hqd)
  by_contra hne
  exact hno_small P.minFac (by omega) hq_prime hq_dvd

private lemma not_isSquare_of_modPow {p c : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hc0 : c % p ≠ 0) (hpow : modPow c ((p - 1) / 2) p ≠ 1) :
    ¬ IsSquare (c : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨r, hr⟩
  have hc_ne : (c : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ c := (ZMod.natCast_eq_zero_iff c p).mp h0
    exact hc0 (Nat.mod_eq_zero_of_dvd hdvd)
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact hc_ne hr
  have hfermat : r ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne
  have hp_odd : 2 * ((p - 1) / 2) = p - 1 := by
    have h2 : p % 2 ≠ 0 := by
      intro h0
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    omega
  have h1 : (c : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [hr, ← sq, ← pow_mul, hp_odd, hfermat]
  have hcast : ((c ^ ((p - 1) / 2) : ℕ) : ZMod p) = (1 : ZMod p) := by
    simpa [Nat.cast_pow] using h1
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  rw [modPow_eq] at hpow
  exact hpow hval

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2 ∨ n < d * d ∨ n % d ≠ 0))

private lemma isPrimeSmall_of_prime {p : ℕ} (hp : p.Prime) : isPrimeSmall p = true := by
  unfold isPrimeSmall
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, ?_⟩
  intro d hd
  rw [List.mem_range] at hd
  rw [decide_eq_true_eq]
  by_contra h
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private def checkOne (p : ℕ) : Bool :=
  if !isPrimeSmall p || p == 2 then true
  else
    (List.range p).any (fun r => (r * r + 1) % p == 0) ||
    ([2, 3, 5, 11, 37] : List ℕ).any (fun c =>
      c % p != 0 && modPow c ((p - 1) / 2) p != 1)

private lemma all_ok : (List.range 301).all checkOne = true := by
  decide +kernel

theorem main : OMA.R_OeisA167604_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro p hp300 hp _ hneg1
  by_cases hp2 : p = 2
  · subst hp2
    exfalso
    exact hneg1 ⟨1, by decide⟩
  have hp_gt2 : 2 < p := by
    have := hp.two_le
    omega
  have hchk := List.all_eq_true.mp all_ok p (List.mem_range.mpr (by omega))
  unfold checkOne at hchk
  rw [isPrimeSmall_of_prime hp, beq_false_of_ne hp2] at hchk
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    Bool.or_eq_true] at hchk
  rcases hchk with hsq | hqnr
  · exfalso
    rw [List.any_eq_true] at hsq
    obtain ⟨r, _, hr⟩ := hsq
    have hmod : (r * r + 1) % p = 0 := beq_iff_eq.mp hr
    have hdvd : p ∣ r * r + 1 := Nat.dvd_of_mod_eq_zero hmod
    have hz : ((r * r + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    exact hneg1 ⟨(r : ZMod p), eq_neg_of_add_eq_zero_left hz |>.symm⟩
  · rw [List.any_eq_true] at hqnr
    obtain ⟨c, hc_mem, hc_ok⟩ := hqnr
    rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hc_ok
    have hnsq : ¬ IsSquare (c : ZMod p) := not_isSquare_of_modPow hp hp_gt2 hc_ok.1 hc_ok.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_mem
    rcases hc_mem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [a_1]; exact hnsq⟩
    · exact ⟨1, by rw [a_2]; exact hnsq⟩
    · exact ⟨2, by rw [a_3]; exact hnsq⟩
    · exact ⟨3, by rw [a_4]; exact hnsq⟩
    · exact ⟨4, by rw [a_5]; exact hnsq⟩

end OeisA167604H1Proof

theorem OMA.solution : OMA.R_OeisA167604_conjecture_R1_H2_R1_H1_R1.H1 :=
  OeisA167604H1Proof.main
