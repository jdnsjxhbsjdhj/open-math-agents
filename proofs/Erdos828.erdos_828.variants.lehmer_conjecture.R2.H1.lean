import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2
import Mathlib

-- Credit: @longvvy

/-!
# Lehmer's Totient Conjecture for `ω(n) ≤ 7`

We prove that no composite integer `n > 1` with at most 7 distinct prime factors satisfies
`Nat.totient n ∣ n - 1`.
-/

namespace OMA.P_Erdos828_erdos_828_variants_lehmer_conjecture_R2_H1

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (hp_prime.coprime_iff_not_dvd).mpr fun hd =>
        hp (by rwa [(Nat.prime_dvd_prime_iff_eq hp_prime (hs_prime q hq)).mp hd])
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
      Nat.totient_prime hp_prime, ih hs_prime]

private lemma prime_of_totient_eq_sub_one {n : ℕ} (hn : 1 < n) (hφ : Nat.totient n = n - 1) :
    n.Prime := by
  by_contra hnp
  let p := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
  have hp_lt : p < n := lt_of_le_of_ne hp_le fun h => hnp (h ▸ hp_prime)
  have hsub : (Finset.range n).filter (Nat.Coprime n) ⊆ ((Finset.range n).erase 0).erase p := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, hk.1⟩
    · intro hkp
      subst hkp
      have h1 : p ∣ Nat.gcd n p := Nat.dvd_gcd hp_dvd dvd_rfl
      rw [hk.2.gcd_eq_one] at h1
      exact hp_prime.not_dvd_one h1
    · intro hk0
      subst hk0
      have h1 : n = 1 := by simpa [Nat.Coprime] using hk.2
      omega
  have hp_mem : p ∈ (Finset.range n).erase 0 := by
    rw [Finset.mem_erase, Finset.mem_range]
    exact ⟨hp_prime.ne_zero, hp_lt⟩
  have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hcard : Nat.totient n ≤ n - 2 := by
    rw [Nat.totient]
    calc
      ((Finset.range n).filter (Nat.Coprime n)).card
          ≤ (((Finset.range n).erase 0).erase p).card := Finset.card_le_card hsub
      _ = n - 2 := by
        rw [Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range]
        omega
  omega

private lemma mul_pred_le_pred_mul {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    a * (b - 1) ≤ (a - 1) * b := by
  rcases Nat.exists_eq_add_of_le hb with ⟨b', rfl⟩
  rcases Nat.exists_eq_add_of_le hba with ⟨d, rfl⟩
  have h1 : 1 + b' - 1 = b' := by omega
  have h2 : 1 + b' + d - 1 = b' + d := by omega
  rw [h1, h2]
  nlinarith

private lemma prod_bound_of_finset (S L : Finset ℕ) (M₀ : ℕ)
    (hM₀ : 2 ≤ M₀)
    (hcard : S.card ≤ L.card)
    (hL_ge : ∀ q ∈ L, 2 ≤ q)
    (hL_le : ∀ q ∈ L, q ≤ M₀)
    (hS_out : ∀ p ∈ S, p ∉ L → M₀ ≤ p) :
    (∏ p ∈ S, p) * (∏ q ∈ L, (q - 1)) ≤ (∏ p ∈ S, (p - 1)) * (∏ q ∈ L, q) := by
  let A := S \ L
  let B := L \ S
  let C := S ∩ L
  have hAB : A.card ≤ B.card := by
    have h1 := Finset.card_inter_add_card_sdiff S L
    have h2 := Finset.card_inter_add_card_sdiff L S
    rw [Finset.inter_comm] at h2
    change C.card + A.card = S.card at h1
    change C.card + B.card = L.card at h2
    omega
  have hA : (∏ a ∈ A, a) * (M₀ - 1) ^ A.card ≤ (∏ a ∈ A, (a - 1)) * M₀ ^ A.card := by
    calc
      (∏ a ∈ A, a) * (M₀ - 1) ^ A.card
          = ∏ a ∈ A, (a * (M₀ - 1)) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ a ∈ A, ((a - 1) * M₀) := by
        refine Finset.prod_le_prod' fun a ha => ?_
        rw [Finset.mem_sdiff] at ha
        exact mul_pred_le_pred_mul (by omega) (hS_out a ha.1 ha.2)
      _ = (∏ a ∈ A, (a - 1)) * M₀ ^ A.card := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hA' : (∏ a ∈ A, a) * (M₀ - 1) ^ B.card ≤ (∏ a ∈ A, (a - 1)) * M₀ ^ B.card := by
    have hpow : (M₀ - 1) ^ (B.card - A.card) ≤ M₀ ^ (B.card - A.card) :=
      Nat.pow_le_pow_left (Nat.sub_le M₀ 1) _
    have hsum : A.card + (B.card - A.card) = B.card := Nat.add_sub_of_le hAB
    calc
      (∏ a ∈ A, a) * (M₀ - 1) ^ B.card
          = ((∏ a ∈ A, a) * (M₀ - 1) ^ A.card) * (M₀ - 1) ^ (B.card - A.card) := by
        rw [mul_assoc, ← pow_add, hsum]
      _ ≤ ((∏ a ∈ A, (a - 1)) * M₀ ^ A.card) * (M₀ - 1) ^ (B.card - A.card) :=
        Nat.mul_le_mul_right _ hA
      _ ≤ ((∏ a ∈ A, (a - 1)) * M₀ ^ A.card) * M₀ ^ (B.card - A.card) :=
        Nat.mul_le_mul_left _ hpow
      _ = (∏ a ∈ A, (a - 1)) * M₀ ^ B.card := by
        rw [mul_assoc, ← pow_add, hsum]
  have hB : M₀ ^ B.card * (∏ b ∈ B, (b - 1)) ≤ (M₀ - 1) ^ B.card * (∏ b ∈ B, b) := by
    calc
      M₀ ^ B.card * (∏ b ∈ B, (b - 1))
          = ∏ b ∈ B, (M₀ * (b - 1)) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ b ∈ B, ((M₀ - 1) * b) := by
        refine Finset.prod_le_prod' fun b hb => ?_
        rw [Finset.mem_sdiff] at hb
        exact mul_pred_le_pred_mul (by have := hL_ge b hb.1; omega) (hL_le b hb.1)
      _ = (M₀ - 1) ^ B.card * (∏ b ∈ B, b) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hpos : 0 < (M₀ - 1) ^ B.card * M₀ ^ B.card :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hAB_prod : (∏ a ∈ A, a) * (∏ b ∈ B, (b - 1)) ≤ (∏ a ∈ A, (a - 1)) * (∏ b ∈ B, b) := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      (M₀ - 1) ^ B.card * M₀ ^ B.card * ((∏ a ∈ A, a) * (∏ b ∈ B, (b - 1)))
          = ((∏ a ∈ A, a) * (M₀ - 1) ^ B.card) * (M₀ ^ B.card * (∏ b ∈ B, (b - 1))) := by ring
      _ ≤ ((∏ a ∈ A, (a - 1)) * M₀ ^ B.card) * ((M₀ - 1) ^ B.card * (∏ b ∈ B, b)) :=
        Nat.mul_le_mul hA' hB
      _ = (M₀ - 1) ^ B.card * M₀ ^ B.card * ((∏ a ∈ A, (a - 1)) * (∏ b ∈ B, b)) := by ring
  have hS_split : ∀ f : ℕ → ℕ, ∏ p ∈ S, f p = (∏ p ∈ C, f p) * (∏ p ∈ A, f p) :=
    fun f => (Finset.prod_inter_mul_prod_sdiff S L f).symm
  have hL_split : ∀ f : ℕ → ℕ, ∏ q ∈ L, f q = (∏ q ∈ C, f q) * (∏ q ∈ B, f q) := by
    intro f
    have h := (Finset.prod_inter_mul_prod_sdiff L S f).symm
    rwa [Finset.inter_comm] at h
  rw [hS_split (fun p => p), hS_split (fun p => p - 1),
    hL_split (fun q => q), hL_split (fun q => q - 1)]
  calc
    (∏ p ∈ C, p) * (∏ p ∈ A, p) * ((∏ q ∈ C, (q - 1)) * (∏ q ∈ B, (q - 1)))
        = (∏ p ∈ C, p) * (∏ q ∈ C, (q - 1)) * ((∏ p ∈ A, p) * (∏ q ∈ B, (q - 1))) := by ring
    _ ≤ (∏ p ∈ C, p) * (∏ q ∈ C, (q - 1)) * ((∏ p ∈ A, (p - 1)) * (∏ q ∈ B, q)) :=
      Nat.mul_le_mul_left _ hAB_prod
    _ = (∏ p ∈ C, (p - 1)) * (∏ p ∈ A, (p - 1)) * ((∏ q ∈ C, q) * (∏ q ∈ B, q)) := by ring

private lemma small_primes_ge3 :
    ∀ p ∈ Finset.range 19, p.Prime ∧ p ≠ 2 → p ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
  decide

private lemma small_primes_ge5_ne11 :
    ∀ p ∈ Finset.range 29, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 11 →
      p ∈ ({5, 7, 13, 17, 19, 23, 29} : Finset ℕ) := by
  decide

private lemma small_primes_ge7 :
    ∀ p ∈ Finset.range 29, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 →
      p ∈ ({7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
  decide

private theorem lehmer_omega_le_seven :
    OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2.H1 := by
  intro n hn hnp hcard hdvd
  have hn0 : n ≠ 0 := by omega
  obtain ⟨M, hM_eq⟩ := hdvd
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt
    push Not at hlt
    interval_cases M
    · simp at hM_eq; omega
    · simp at hM_eq
      exact hnp (prime_of_totient_eq_sub_one hn hM_eq.symm)
  set S := n.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hS_dvd : ∀ p ∈ S, p ∣ n := fun p hp => Nat.dvd_of_mem_primeFactors hp
  have hsq : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
    intro p hp hp2
    set k := n.factorization p
    have hk2 : 2 ≤ k := (hp.pow_dvd_iff_le_factorization hn0).mp hp2
    have hpk_dvd : p ^ k ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr le_rfl
    set m := n / p ^ k
    have hsplit : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
    have hcop : Nat.Coprime (p ^ k) m := by
      refine Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr fun hpm => ?_)
      have hpk1 : p ^ (k + 1) ∣ n := by
        rw [hsplit, pow_succ]
        exact mul_dvd_mul_left (p ^ k) hpm
      have hk_le : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hn0).mp hpk1
      omega
    have hφ_dvd : p ∣ Nat.totient n := by
      rw [hsplit, Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _
    have hp_sub : p ∣ n - 1 := dvd_trans hφ_dvd ⟨M, hM_eq⟩
    have hp_n : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2
    have hp_1 : p ∣ 1 := (Nat.dvd_sub_iff_right (by omega : 1 ≤ n) hp_n).mp hp_sub
    exact hp.not_dvd_one hp_1
  have hfac1 : ∀ p ∈ S, n.factorization p = 1 := by
    intro p hp
    have hp_prime : p.Prime := hS_prime p hp
    have hpos : 0 < n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [S, Nat.support_factorization] using hp))
    have hlt2 : n.factorization p < 2 := by
      by_contra hge
      push Not at hge
      exact hsq p hp_prime ((hp_prime.pow_dvd_iff_le_factorization hn0).mpr hge)
    omega
  have hn_prod : ∏ p ∈ S, p = n := by
    calc
      ∏ p ∈ S, p = ∏ p ∈ S, p ^ (n.factorization p) :=
        Finset.prod_congr rfl fun p hp => by rw [hfac1 p hp, pow_one]
      _ = n.factorization.prod (· ^ ·) := by
        rw [Finsupp.prod, Nat.support_factorization]
      _ = n := Nat.prod_factorization_pow_eq_self hn0
  have hφ_prod : Nat.totient n = ∏ p ∈ S, (p - 1) := by
    rw [← hn_prod, totient_prod_primes S hS_prime]
  have hno_dvd : ∀ p ∈ S, ∀ q ∈ S, ¬ (p ∣ q - 1) := by
    intro p hp q hq hpdvd
    have hq_dvd_φ : q - 1 ∣ Nat.totient n := by
      rw [hφ_prod]
      exact Finset.dvd_prod_of_mem (fun r => r - 1) hq
    have hp_sub : p ∣ n - 1 := dvd_trans hpdvd (dvd_trans hq_dvd_φ ⟨M, hM_eq⟩)
    have hp_1 : p ∣ 1 := (Nat.dvd_sub_iff_right (by omega : 1 ≤ n) (hS_dvd p hp)).mp hp_sub
    exact (hS_prime p hp).not_dvd_one hp_1
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt
    push Not at hlt
    interval_cases hSc : S.card
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hSc
      rw [hSe, Finset.prod_empty] at hn_prod
      omega
    · obtain ⟨p, hSp⟩ := Finset.card_eq_one.mp hSc
      have hp_mem : p ∈ S := by rw [hSp]; exact Finset.mem_singleton_self p
      have hp_prime : p.Prime := hS_prime p hp_mem
      rw [hSp, Finset.prod_singleton] at hn_prod
      exact hnp (hn_prod ▸ hp_prime)
  have h2_not_mem : 2 ∉ S := by
    intro h2
    have hne : (S.erase 2).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard_e := Finset.card_erase_of_mem h2
      rw [hemp, Finset.card_empty] at hcard_e
      omega
    obtain ⟨q, hq⟩ := hne
    rw [Finset.mem_erase] at hq
    have hq_odd : Odd q := (hS_prime q hq.2).odd_of_ne_two hq.1
    have h2_dvd : 2 ∣ q - 1 := by
      rcases hq_odd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    exact hno_dvd 2 h2 q hq.2 h2_dvd
  have hM_bound : ∀ L : Finset ℕ, ∀ M₀ : ℕ,
      2 ≤ M₀ → S.card ≤ L.card →
      (∀ q ∈ L, 2 ≤ q) → (∀ q ∈ L, q ≤ M₀) →
      (∀ p ∈ S, p ∉ L → M₀ ≤ p) →
      M * (∏ q ∈ L, (q - 1)) < ∏ q ∈ L, q := by
    intro L M₀ hM₀ hcardL hL_ge hL_le hS_out
    have hlt : M * (∏ p ∈ S, (p - 1)) < ∏ p ∈ S, p := by
      rw [hn_prod, ← hφ_prod, mul_comm, ← hM_eq]
      omega
    have hprod := prod_bound_of_finset S L M₀ hM₀ hcardL hL_ge hL_le hS_out
    have hL_pos : 0 < ∏ q ∈ L, (q - 1) := by
      refine Finset.prod_pos fun q hq => ?_
      have := hL_ge q hq
      omega
    have h1 : (∏ p ∈ S, (p - 1)) * (M * ∏ q ∈ L, (q - 1)) <
        (∏ p ∈ S, (p - 1)) * (∏ q ∈ L, q) := by
      calc
        (∏ p ∈ S, (p - 1)) * (M * ∏ q ∈ L, (q - 1))
            = (M * ∏ p ∈ S, (p - 1)) * (∏ q ∈ L, (q - 1)) := by ring
        _ < (∏ p ∈ S, p) * (∏ q ∈ L, (q - 1)) := Nat.mul_lt_mul_of_pos_right hlt hL_pos
        _ ≤ (∏ p ∈ S, (p - 1)) * (∏ q ∈ L, q) := hprod
    exact Nat.lt_of_mul_lt_mul_left h1
  have hM_eq2 : M = 2 := by
    let L3 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19}
    have hlt := hM_bound L3 19 (by decide) (by simpa [L3] using hcard)
      (by decide) (by decide) (by
        intro p hp hpL
        by_contra hlt19
        push Not at hlt19
        have hp2 : p ≠ 2 := fun h => h2_not_mem (h ▸ hp)
        exact hpL (small_primes_ge3 p (Finset.mem_range.mpr hlt19) ⟨hS_prime p hp, hp2⟩))
    have hge : ∏ q ∈ L3, q ≤ 3 * ∏ q ∈ L3, (q - 1) := by decide
    have hlt3 : M < 3 := by
      by_contra hge3
      push Not at hge3
      have h1 : 3 * ∏ q ∈ L3, (q - 1) ≤ M * ∏ q ∈ L3, (q - 1) :=
        Nat.mul_le_mul_right _ hge3
      omega
    omega
  have h3_not_mem : 3 ∉ S := by
    intro h3
    have h3_dvd_n : 3 ∣ n := hS_dvd 3 h3
    have hn_sub_mod : (n - 1) % 3 = 2 := by
      rcases h3_dvd_n with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      omega
    have hrest_mod : (∏ q ∈ S.erase 3, (q - 1)) % 3 = 1 := by
      have hmod_one : ∀ T : Finset ℕ, (∀ q ∈ T, (q - 1) % 3 = 1) →
          (∏ q ∈ T, (q - 1)) % 3 = 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a t ha ih =>
          intro hT
          rw [Finset.prod_insert ha, Nat.mul_mod, hT a (Finset.mem_insert_self a t),
            ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))]
      apply hmod_one
      intro q hq
      rw [Finset.mem_erase] at hq
      have hq_prime : q.Prime := hS_prime q hq.2
      have h3_ndvd_q : ¬ (3 ∣ q) := fun hd =>
        hq.1 ((Nat.prime_dvd_prime_iff_eq (by decide) hq_prime).mp hd).symm
      have h3_ndvd_q1 : ¬ (3 ∣ q - 1) := hno_dvd 3 h3 q hq.2
      have hq_ge : 2 ≤ q := hq_prime.two_le
      omega
    have hφ_mod : Nat.totient n % 3 = 2 := by
      rw [hφ_prod, ← Finset.mul_prod_erase S (fun q => q - 1) h3, Nat.mul_mod, hrest_mod]
    have hMφ_mod : (Nat.totient n * M) % 3 = 1 := by
      rw [Nat.mul_mod, hφ_mod, hM_eq2]
    rw [← hM_eq] at hMφ_mod
    omega
  by_cases h5 : 5 ∈ S
  · let L5 : Finset ℕ := {5, 7, 13, 17, 19, 23, 29}
    have h11_not_mem : 11 ∉ S := fun h11 => hno_dvd 5 h5 11 h11 (by decide)
    have hlt := hM_bound L5 29 (by decide) (by simpa [L5] using hcard)
      (by decide) (by decide) (by
        intro p hp hpL
        by_contra hlt29
        push Not at hlt29
        have hp2 : p ≠ 2 := fun h => h2_not_mem (h ▸ hp)
        have hp3 : p ≠ 3 := fun h => h3_not_mem (h ▸ hp)
        have hp11 : p ≠ 11 := fun h => h11_not_mem (h ▸ hp)
        exact hpL (small_primes_ge5_ne11 p (Finset.mem_range.mpr hlt29)
          ⟨hS_prime p hp, hp2, hp3, hp11⟩))
    have hge : ∏ q ∈ L5, q ≤ 2 * ∏ q ∈ L5, (q - 1) := by decide
    rw [hM_eq2] at hlt
    omega
  · let L7 : Finset ℕ := {7, 11, 13, 17, 19, 23, 29}
    have hlt := hM_bound L7 29 (by decide) (by simpa [L7] using hcard)
      (by decide) (by decide) (by
        intro p hp hpL
        by_contra hlt29
        push Not at hlt29
        have hp2 : p ≠ 2 := fun h => h2_not_mem (h ▸ hp)
        have hp3 : p ≠ 3 := fun h => h3_not_mem (h ▸ hp)
        have hp5 : p ≠ 5 := fun h => h5 (h ▸ hp)
        exact hpL (small_primes_ge7 p (Finset.mem_range.mpr hlt29)
          ⟨hS_prime p hp, hp2, hp3, hp5⟩))
    have hge : ∏ q ∈ L7, q ≤ 2 * ∏ q ∈ L7, (q - 1) := by decide
    rw [hM_eq2] at hlt
    omega

end OMA.P_Erdos828_erdos_828_variants_lehmer_conjecture_R2_H1

theorem OMA.solution : OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2.H1 :=
  OMA.P_Erdos828_erdos_828_variants_lehmer_conjecture_R2_H1.lehmer_omega_le_seven
