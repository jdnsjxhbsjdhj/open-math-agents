import OMAReductions.R_oeis_a067992_R4_H2_R1

/-!
Proof of hypothesis H1 of reduction oeis-a067992.R4.H2.R1 via inclusion-exclusion over
prime factors of d * u and elementary Euler totient bounds.
-/

-- Step oeis-a067992.R4.H2.R1.H1: hypothesis H1 of reduction oeis-a067992.R4.H2.R1
-- Credit: @ordinarybob

open Finset

private lemma card_filter_dvd_Ico {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((Ico a b).filter (k ∣ ·)).card = (b - 1) / k - (a - 1) / k := by
  have h1 : ∀ N : ℕ, ((Ico 1 (N + 1)).filter (k ∣ ·)).card = N / k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show Ico 1 (N + 1 + 1) = insert (N + 1) (Ico 1 (N + 1)) by
        ext x; simp only [mem_Ico, mem_insert]; omega]
      rw [filter_insert]
      have hnotmem : N + 1 ∉ (Ico 1 (N + 1)).filter (k ∣ ·) := by
        simp [mem_filter, mem_Ico]
      by_cases hd : k ∣ N + 1
      · rw [if_pos hd, card_insert_of_notMem hnotmem, ih, Nat.succ_div_of_dvd hd]
      · rw [if_neg hd, ih, Nat.succ_div_of_not_dvd hd]
  have hdisj : Disjoint ((Ico 1 a).filter (k ∣ ·)) ((Ico a b).filter (k ∣ ·)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter, mem_Ico] at hx1 hx2
    omega
  have hunion : (Ico 1 a).filter (k ∣ ·) ∪ (Ico a b).filter (k ∣ ·) = (Ico 1 b).filter (k ∣ ·) := by
    ext x
    simp only [mem_union, mem_filter, mem_Ico]
    omega
  have hcard := card_union_of_disjoint hdisj
  rw [hunion] at hcard
  have ha' : Ico 1 a = Ico 1 ((a - 1) + 1) := by congr 1; omega
  have hb' : Ico 1 b = Ico 1 ((b - 1) + 1) := by congr 1; omega
  rw [ha', hb', h1 (a - 1), h1 (b - 1)] at hcard
  omega

private lemma totient_eq_mobius_powerset {m : ℕ} :
    (m.totient : ℤ) =
      ∑ s ∈ m.primeFactors.powerset, (-1 : ℤ) ^ s.card * ((m / ∏ p ∈ s, p : ℕ) : ℤ) := by
  let S := m.primeFactors
  let r := ∏ p ∈ S, p
  have hr_dvd : r ∣ m := Nat.prod_primeFactors_dvd m
  have hq : m / r * r = m := Nat.div_mul_cancel hr_dvd
  have htot_nat : m.totient = (m / r) * ∏ p ∈ S, (p - 1) := Nat.totient_eq_div_primeFactors_mul m
  have htot_int : (m.totient : ℤ) = ((m / r : ℕ) : ℤ) * ∏ p ∈ S, ((p : ℤ) - 1) := by
    rw [htot_nat, Nat.cast_mul, Nat.cast_prod]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [htot_int]
  have hprod_sub :
      (∏ p ∈ S, ((p : ℤ) - 1)) =
        ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card * ∏ p ∈ S \ s, (p : ℤ) := by
    have hrew : (∏ p ∈ S, ((p : ℤ) - 1)) = ∏ p ∈ S, ((-1 : ℤ) + (p : ℤ)) :=
      prod_congr rfl fun _ _ => by ring
    rw [hrew, Finset.prod_add]
    refine sum_congr rfl fun s _ => ?_
    simp
  rw [hprod_sub, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsub : s ⊆ S := mem_powerset.mp hs
  have hr_split : (∏ p ∈ S \ s, p) * (∏ p ∈ s, p) = r := by
    dsimp only [r]
    exact Finset.prod_sdiff hsub
  have hpos : 0 < ∏ p ∈ s, p :=
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
  have hdiv_eq : m / ∏ p ∈ s, p = (m / r) * ∏ p ∈ S \ s, p := by
    have hmul : ((m / r) * ∏ p ∈ S \ s, p) * ∏ p ∈ s, p = m := by
      rw [mul_assoc, hr_split, hq]
    exact (Nat.div_eq_of_eq_mul_left hpos hmul.symm)
  rw [hdiv_eq, Nat.cast_mul, Nat.cast_prod]
  ring

private lemma coprime_Ico_mobius_bound {m a b : ℕ} (hm : 0 < m) (ha : 1 ≤ a) (hab : a ≤ b) :
    (b - a) * m.totient ≤ m * (((Ico a b).filter (Nat.Coprime m)).card + 2 ^ m.primeFactors.card) := by
  let S := m.primeFactors
  have hprod_mem : ∀ s ∈ S.powerset, ∏ p ∈ s, p ∣ m := by
    intro s hs
    exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.mp hs)).trans
      (Nat.prod_primeFactors_dvd m)
  have hprod_pos : ∀ s ∈ S.powerset, 0 < ∏ p ∈ s, p := fun s hs =>
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)).pos
  have hchar : ∀ n : ℕ,
      (if Nat.Coprime m n then (1 : ℤ) else 0) =
        ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card * (if (∏ p ∈ s, p) ∣ n then 1 else 0) := by
    intro n
    let T := S.filter (fun p => p ∣ n)
    have hdiv : ∀ s ∈ S.powerset, ((∏ p ∈ s, p) ∣ n ↔ s ⊆ T) := by
      intro s hs
      have hsub : s ⊆ S := mem_powerset.mp hs
      constructor
      · intro hd p hp
        exact mem_filter.mpr ⟨hsub hp, (dvd_prod_of_mem _ hp).trans hd⟩
      · intro hsT
        have hcop : Set.Pairwise (s : Set ℕ) fun p q => Nat.Coprime p q := by
          intro p hp q hq hpq
          exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hsub hp))
            (Nat.prime_of_mem_primeFactors (hsub hq))).mpr hpq
        have hcop_dvd : ∀ t : Finset ℕ, t ⊆ s → (∀ p ∈ t, p ∣ n) → (∏ p ∈ t, p) ∣ n := by
          intro t ht htn
          induction t using Finset.induction_on with
          | empty => simp
          | @insert p t' hpt' ih =>
            rw [prod_insert hpt']
            have hp_mem : p ∈ s := ht (mem_insert_self p t')
            have ht'_sub : t' ⊆ s := (subset_insert p t').trans ht
            have hcp : Nat.Coprime p (∏ q ∈ t', q) :=
              Nat.Coprime.prod_right fun q hq => hcop hp_mem (ht'_sub hq) (fun h => hpt' (h ▸ hq))
            exact hcp.mul_dvd_of_dvd_of_dvd (htn p (mem_insert_self p t'))
              (ih ht'_sub fun q hq => htn q (mem_insert_of_mem hq))
        exact hcop_dvd s Subset.rfl fun p hp => (mem_filter.mp (hsT hp)).2
    have hsum1 :
        ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card * (if (∏ p ∈ s, p) ∣ n then 1 else 0) =
          ∑ s ∈ T.powerset, (-1 : ℤ) ^ s.card := by
      calc
        ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card * (if (∏ p ∈ s, p) ∣ n then 1 else 0)
            = ∑ s ∈ S.powerset.filter (fun s => (∏ p ∈ s, p) ∣ n), (-1 : ℤ) ^ s.card := by
              rw [sum_filter]
              refine sum_congr rfl fun s _ => ?_
              split_ifs <;> simp
        _ = ∑ s ∈ T.powerset, (-1 : ℤ) ^ s.card := by
              refine sum_congr ?_ fun _ _ => rfl
              ext s
              simp only [mem_filter, mem_powerset]
              constructor
              · rintro ⟨hs, hd⟩
                exact (hdiv s (mem_powerset.mpr hs)).mp hd
              · intro hsT
                have hsS : s ⊆ S := hsT.trans (filter_subset _ _)
                exact ⟨hsS, (hdiv s (mem_powerset.mpr hsS)).mpr hsT⟩
    rw [hsum1]
    have hbin : ∑ s ∈ T.powerset, (-1 : ℤ) ^ s.card = if T = ∅ then 1 else 0 := by
      have h0 : ∑ s ∈ T.powerset, (∏ _p ∈ s, (-1 : ℤ)) = ∏ _p ∈ T, (1 + (-1 : ℤ)) := by
        rw [Finset.prod_one_add]
      have h1 : ∀ s ∈ T.powerset, (-1 : ℤ) ^ s.card = ∏ _p ∈ s, (-1 : ℤ) := fun s _ => by simp
      rw [sum_congr rfl h1, h0]
      by_cases hT : T = ∅
      · rw [hT, if_pos rfl, prod_empty]
      · rw [if_neg hT]
        obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hT
        exact prod_eq_zero hp (by norm_num)
    rw [hbin]
    have hcop_iff : Nat.Coprime m n ↔ T = ∅ := by
      constructor
      · intro hcop
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpS, hpn⟩ := mem_filter.mp hp
        have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpS) hpn
        exact (Nat.prime_of_mem_primeFactors hpS).not_dvd_one hp1
      · intro hTe
        by_contra hnc
        obtain ⟨p, hpp, hpg⟩ := Nat.exists_prime_and_dvd hnc
        have hpT : p ∈ T := mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpg.trans (Nat.gcd_dvd_left m n), hm.ne'⟩,
            hpg.trans (Nat.gcd_dvd_right m n)⟩
        rw [hTe] at hpT
        exact notMem_empty p hpT
    by_cases h1 : Nat.Coprime m n
    · rw [if_pos h1, if_pos (hcop_iff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hcop_iff.mpr h2))]
  have hcount :
      (((Ico a b).filter (Nat.Coprime m)).card : ℤ) =
        ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card * (((Ico a b).filter (fun n => (∏ p ∈ s, p) ∣ n)).card : ℤ) := by
    have hL : (((Ico a b).filter (Nat.Coprime m)).card : ℤ) =
        ∑ n ∈ Ico a b, (if Nat.Coprime m n then (1 : ℤ) else 0) := by
      simp [sum_boole]
    rw [hL]
    simp_rw [hchar]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum]
    congr 1
    simp [sum_boole]
  have hdiff :
      ((b - a : ℕ) : ℤ) * (m.totient : ℤ) - (m : ℤ) * (((Ico a b).filter (Nat.Coprime m)).card : ℤ) ≤
        (m : ℤ) * ((2 ^ S.card : ℕ) : ℤ) := by
    rw [totient_eq_mobius_powerset, hcount, mul_sum, mul_sum, ← sum_sub_distrib]
    have hterm : ∀ s ∈ S.powerset,
        ((b - a : ℕ) : ℤ) * ((-1 : ℤ) ^ s.card * ((m / ∏ p ∈ s, p : ℕ) : ℤ)) -
          (m : ℤ) * ((-1 : ℤ) ^ s.card * (((Ico a b).filter (fun n => (∏ p ∈ s, p) ∣ n)).card : ℤ)) ≤
          (m : ℤ) := by
      intro s hs
      set k := ∏ p ∈ s, p
      have hkpos : 0 < k := hprod_pos s hs
      have hkdvd : k ∣ m := hprod_mem s hs
      have hmk : ((m / k : ℕ) : ℤ) * (k : ℤ) = (m : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hkdvd
      have hcard_eq : ((Ico a b).filter (k ∣ ·)).card = (b - 1) / k - (a - 1) / k :=
        card_filter_dvd_Ico ha hab
      have hdiv_le : (a - 1) / k ≤ (b - 1) / k := Nat.div_le_div_right (by omega)
      have hmod_a : ((k : ℤ) * (((a - 1) / k : ℕ) : ℤ)) + (((a - 1) % k : ℕ) : ℤ) = ((a - 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.div_add_mod (a - 1) k
      have hmod_b : ((k : ℤ) * (((b - 1) / k : ℕ) : ℤ)) + (((b - 1) % k : ℕ) : ℤ) = ((b - 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.div_add_mod (b - 1) k
      have hma_lt : (((a - 1) % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast Nat.mod_lt (a - 1) hkpos
      have hmb_lt : (((b - 1) % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast Nat.mod_lt (b - 1) hkpos
      have hma_nn : (0 : ℤ) ≤ (((a - 1) % k : ℕ) : ℤ) := Nat.cast_nonneg _
      have hmb_nn : (0 : ℤ) ≤ (((b - 1) % k : ℕ) : ℤ) := Nat.cast_nonneg _
      have hba_eq : ((b - a : ℕ) : ℤ) = ((b - 1 : ℕ) : ℤ) - ((a - 1 : ℕ) : ℤ) := by omega
      have herr : |((b - a : ℕ) : ℤ) - (k : ℤ) * (((Ico a b).filter (k ∣ ·)).card : ℤ)| ≤ (k : ℤ) := by
        rw [hcard_eq, Nat.cast_sub hdiv_le, mul_sub, hba_eq, abs_le]
        constructor <;> linarith only [hmod_a, hmod_b, hma_lt, hmb_lt, hma_nn, hmb_nn]
      have hrew :
          ((b - a : ℕ) : ℤ) * ((-1 : ℤ) ^ s.card * ((m / k : ℕ) : ℤ)) -
            (m : ℤ) * ((-1 : ℤ) ^ s.card * (((Ico a b).filter (k ∣ ·)).card : ℤ)) =
            (-1 : ℤ) ^ s.card * ((m / k : ℕ) : ℤ) *
              (((b - a : ℕ) : ℤ) - (k : ℤ) * (((Ico a b).filter (k ∣ ·)).card : ℤ)) := by
        calc
          _ = ((b - a : ℕ) : ℤ) * ((-1 : ℤ) ^ s.card * ((m / k : ℕ) : ℤ)) -
              (((m / k : ℕ) : ℤ) * (k : ℤ)) * ((-1 : ℤ) ^ s.card * (((Ico a b).filter (k ∣ ·)).card : ℤ)) := by
                rw [hmk]
          _ = _ := by ring
      rw [hrew]
      have habs :
          |(-1 : ℤ) ^ s.card * ((m / k : ℕ) : ℤ) *
            (((b - a : ℕ) : ℤ) - (k : ℤ) * (((Ico a b).filter (k ∣ ·)).card : ℤ))| ≤ (m : ℤ) := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          ((m / k : ℕ) : ℤ) * |((b - a : ℕ) : ℤ) - (k : ℤ) * (((Ico a b).filter (k ∣ ·)).card : ℤ)|
              ≤ ((m / k : ℕ) : ℤ) * (k : ℤ) := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _)
          _ = (m : ℤ) := hmk
      exact (le_abs_self _).trans habs
    calc
      ∑ s ∈ S.powerset,
          (((b - a : ℕ) : ℤ) * ((-1 : ℤ) ^ s.card * ((m / ∏ p ∈ s, p : ℕ) : ℤ)) -
            (m : ℤ) * ((-1 : ℤ) ^ s.card * (((Ico a b).filter (fun n => (∏ p ∈ s, p) ∣ n)).card : ℤ)))
          ≤ ∑ _s ∈ S.powerset, (m : ℤ) := sum_le_sum hterm
      _ = (m : ℤ) * ((2 ^ S.card : ℕ) : ℤ) := by
          rw [sum_const, card_powerset, nsmul_eq_mul, mul_comm]
  have hdiff_nat :
      (((b - a) * m.totient : ℕ) : ℤ) ≤
        ((m * (((Ico a b).filter (Nat.Coprime m)).card + 2 ^ S.card) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add]
    linarith only [hdiff]
  exact_mod_cast hdiff_nat

private lemma totient_sq_lower_bound {u : ℕ} (hu : 0 < u) :
    u * (2 ^ u.primeFactors.card) ^ 2 ≤ 30 * u.totient ^ 2 := by
  have hsmall_all : ∀ s ∈ ({2, 3, 5} : Finset ℕ).powerset,
      (∏ p ∈ s, 4 * p) ≤ 30 * ∏ p ∈ s, (p - 1) ^ 2 := by decide
  have hs : u.primeFactors.filter (· ≤ 5) ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    obtain ⟨hmem, hle⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have h2 := hprime.two_le
    interval_cases p <;> norm_num at *
  have hsmall := hsmall_all _ (mem_powerset.mpr hs)
  have hlarge : (∏ p ∈ u.primeFactors.filter (fun p => ¬ p ≤ 5), 4 * p) ≤
      ∏ p ∈ u.primeFactors.filter (fun p => ¬ p ≤ 5), (p - 1) ^ 2 := by
    refine prod_le_prod' fun p hp => ?_
    have hp5 : ¬ p ≤ 5 := (mem_filter.mp hp).2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ p by omega)
    rw [show 6 + k - 1 = k + 5 by omega]
    nlinarith
  have hprod := Nat.mul_le_mul hsmall hlarge
  rw [Nat.mul_assoc, prod_filter_mul_prod_filter_not, prod_filter_mul_prod_filter_not,
    prod_mul_distrib, prod_const, prod_pow] at hprod
  let r := ∏ p ∈ u.primeFactors, p
  let s := ∏ p ∈ u.primeFactors, (p - 1)
  let q := u / r
  have hq : q * r = u := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd u)
  have hq1 : 1 ≤ q := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hq
    exact hu.ne' hq.symm
  have ht : u.totient = q * s := Nat.totient_eq_div_primeFactors_mul u
  have hpow : (2 ^ u.primeFactors.card) ^ 2 = 4 ^ u.primeFactors.card := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hqle : q ≤ q ^ 2 := by nlinarith
  calc
    u * (2 ^ u.primeFactors.card) ^ 2 = q * (4 ^ u.primeFactors.card * r) := by
      rw [hpow, ← hq]; ring
    _ ≤ q * (30 * s ^ 2) := Nat.mul_le_mul_left q hprod
    _ = 30 * (q * s ^ 2) := by ring
    _ ≤ 30 * (q ^ 2 * s ^ 2) := Nat.mul_le_mul_left 30 (Nat.mul_le_mul_right (s ^ 2) hqle)
    _ = 30 * u.totient ^ 2 := by rw [ht]; ring

private lemma factor_r_bound {d r : ℕ} (hd : 1 < d) (hrpos : 0 < r) (hrd : r ∣ d)
    (hrsf : ∀ p ∈ r.primeFactors, ∏ q ∈ r.primeFactors, q = r) :
    r * 2 ^ r.primeFactors.card ≤ 4 * (3 * (d - 1) * r.totient - r) := by
  have hrle : r ≤ d := Nat.le_of_dvd (by omega) hrd
  by_cases hr1 : r = 1
  · subst hr1
    simp only [Nat.primeFactors_one, card_empty, pow_zero, mul_one, Nat.totient_one]
    omega
  by_cases hr2 : r = 2
  · subst hr2
    have hpf : (2 : ℕ).primeFactors.card = 1 := by
      rw [Nat.prime_two.primeFactors, card_singleton]
    have hphi : (2 : ℕ).totient = 1 := by decide
    rw [hpf, hphi]
    omega
  have hr3 : 3 ≤ r := by omega
  have hphi_ge : 2 ^ r.primeFactors.card ≤ 2 * r.totient := by
    have hrad_eq : ∏ p ∈ r.primeFactors, p = r := by
      obtain ⟨p, hpp, hpr⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
      exact hrsf p (Nat.mem_primeFactors.mpr ⟨hpp, hpr, hrpos.ne'⟩)
    have htot_eq : r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul r, hrad_eq, Nat.div_self hrpos, one_mul]
    rw [htot_eq]
    by_cases h2 : 2 ∈ r.primeFactors
    · have hsplit : ∏ p ∈ r.primeFactors, (p - 1) =
          (2 - 1) * ∏ p ∈ r.primeFactors.erase 2, (p - 1) := (mul_prod_erase _ _ h2).symm
      rw [hsplit, show 2 - 1 = 1 by rfl, one_mul]
      have hcard : r.primeFactors.card = (r.primeFactors.erase 2).card + 1 :=
        (card_erase_add_one h2).symm
      rw [hcard, pow_succ]
      have hprod_ge : 2 ^ (r.primeFactors.erase 2).card ≤ ∏ p ∈ r.primeFactors.erase 2, (p - 1) := by
        rw [← prod_const]
        refine prod_le_prod' fun p hp => ?_
        have hp_ne2 : p ≠ 2 := (mem_erase.mp hp).1
        have hpp := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
        have h2le := hpp.two_le
        omega
      omega
    · have hle : 2 ^ r.primeFactors.card ≤ ∏ p ∈ r.primeFactors, (p - 1) := by
        rw [← prod_const]
        refine prod_le_prod' fun p hp => ?_
        have hp_ne2 : p ≠ 2 := fun h => h2 (h ▸ hp)
        have hpp := Nat.prime_of_mem_primeFactors hp
        have h2le := hpp.two_le
        omega
      omega
  have hmain : r * 2 ^ r.primeFactors.card + 4 * r ≤ 12 * (d - 1) * r.totient := by
    have h1 : r * 2 ^ r.primeFactors.card ≤ 2 * r * r.totient := by
      calc
        r * 2 ^ r.primeFactors.card ≤ r * (2 * r.totient) := Nat.mul_le_mul_left r hphi_ge
        _ = 2 * r * r.totient := by ring
    have hphi_ge2 : 2 ≤ r.totient := by
      have hrad_eq : ∏ p ∈ r.primeFactors, p = r := by
        obtain ⟨p, hpp, hpr⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
        exact hrsf p (Nat.mem_primeFactors.mpr ⟨hpp, hpr, hrpos.ne'⟩)
      have hodd_ex : ∃ p ∈ r.primeFactors, p ≠ 2 := by
        by_contra hnone
        push Not at hnone
        have hsub2 : r.primeFactors ⊆ {2} := fun p hp => mem_singleton.mpr (hnone p hp)
        have hle2 : r ≤ 2 := by
          rw [← hrad_eq]
          by_cases h2m : 2 ∈ r.primeFactors
          · have heq : r.primeFactors = {2} := Subset.antisymm hsub2 (singleton_subset_iff.mpr h2m)
            rw [heq, prod_singleton]
          · have hemp : r.primeFactors = ∅ :=
              eq_empty_iff_forall_notMem.mpr fun p hp => h2m (hnone p hp ▸ hp)
            rw [hemp, prod_empty]
            omega
        omega
      obtain ⟨p, hpS, hp2⟩ := hodd_ex
      have hpp := Nat.prime_of_mem_primeFactors hpS
      have htot_eq : r.totient = ∏ q ∈ r.primeFactors, (q - 1) := by
        rw [Nat.totient_eq_div_primeFactors_mul r, hrad_eq, Nat.div_self hrpos, one_mul]
      rw [htot_eq, ← mul_prod_erase _ _ hpS]
      have hrest_pos : 1 ≤ ∏ q ∈ r.primeFactors.erase p, (q - 1) :=
        prod_pos fun q hq => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).one_lt
      have hp3 : 2 ≤ p - 1 := by have := hpp.two_le; omega
      exact le_mul_of_le_of_one_le hp3 hrest_pos
    have hd1 : 2 * r ≤ 3 * (d - 1) := by omega
    have h2 : 4 * r ≤ 2 * r * r.totient := by nlinarith
    have h3 : 4 * r * r.totient ≤ 6 * (d - 1) * r.totient := by
      have := Nat.mul_le_mul_right r.totient (show 4 * r ≤ 6 * (d - 1) by omega)
      simpa [mul_assoc] using this
    nlinarith
  have hsub_ge : r ≤ 3 * (d - 1) * r.totient := by
    have hphi1 : 1 ≤ r.totient := Nat.totient_pos.mpr hrpos
    calc
      r ≤ 3 * (d - 1) := by omega
      _ = 3 * (d - 1) * 1 := (mul_one _).symm
      _ ≤ 3 * (d - 1) * r.totient := Nat.mul_le_mul_left _ hphi1
  have h12 : 4 * (3 * (d - 1) * r.totient - r) = 12 * (d - 1) * r.totient - 4 * r := by
    rw [Nat.mul_sub_left_distrib]
    ring_nf
  rw [h12]
  omega

theorem OMA.solution : OMA.R_oeis_a067992_R4_H2_R1.H1 := by
  intro d u v hd hu huv hv
  have hdpos : 0 < d := by omega
  have hmpos : 0 < d * u := Nat.mul_pos hdpos hu
  have hv1 : 1 ≤ v := by omega
  have hvdv : v ≤ d * v := Nat.le_mul_of_pos_left v hdpos
  have hmob := coprime_Ico_mobius_bound hmpos hv1 hvdv
  let S := d.primeFactors \ u.primeFactors
  let r := ∏ p ∈ S, p
  have hS_sub_d : S ⊆ d.primeFactors := sdiff_subset
  have hrd : r ∣ d := (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hS_sub_d).trans
    (Nat.prod_primeFactors_dvd d)
  have hrpos : 0 < r := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hS_sub_d hp)).pos
  have hprime_r : r.primeFactors = S := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpp, hpr, _⟩
      obtain ⟨q, hqS, hpq⟩ := hpp.prime.exists_mem_finset_dvd hpr
      have hqp := Nat.prime_of_mem_primeFactors (hS_sub_d hqS)
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq
      exact heq ▸ hqS
    · intro hpS
      exact ⟨Nat.prime_of_mem_primeFactors (hS_sub_d hpS), dvd_prod_of_mem _ hpS, hrpos.ne'⟩
  have hpf_union : (d * u).primeFactors = u.primeFactors ∪ S := by
    rw [Nat.primeFactors_mul hdpos.ne' hu.ne']
    ext p
    simp only [S, mem_union, mem_sdiff]
    tauto
  have hpf_disj : Disjoint u.primeFactors S := disjoint_sdiff_self_right
  have hcard_du : (d * u).primeFactors.card = u.primeFactors.card + r.primeFactors.card := by
    rw [hpf_union, card_union_of_disjoint hpf_disj, hprime_r]
  have htot_rel : (d * u).totient * r = d * u.totient * r.totient := by
    have hdu_rad : ∏ p ∈ (d * u).primeFactors, p = (∏ p ∈ u.primeFactors, p) * r := by
      rw [hpf_union, prod_union hpf_disj]
    have hdu_phi_prod : ∏ p ∈ (d * u).primeFactors, (p - 1) =
        (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ S, (p - 1)) := by
      rw [hpf_union, prod_union hpf_disj]
    have hr_phi : r.totient = ∏ p ∈ S, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul r, hprime_r, Nat.div_self hrpos, one_mul]
    have h1 : (d * u).totient * (∏ p ∈ (d * u).primeFactors, p) =
        d * u * ∏ p ∈ (d * u).primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul (d * u), mul_right_comm,
        Nat.div_mul_cancel (Nat.prod_primeFactors_dvd (d * u))]
    have h2 : u.totient * (∏ p ∈ u.primeFactors, p) =
        u * ∏ p ∈ u.primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul u, mul_right_comm,
        Nat.div_mul_cancel (Nat.prod_primeFactors_dvd u)]
    have hru_pos : 0 < ∏ p ∈ u.primeFactors, p :=
      prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hmul_eq : ((d * u).totient * r) * (∏ p ∈ u.primeFactors, p) =
        (d * u.totient * r.totient) * (∏ p ∈ u.primeFactors, p) := by
      calc
        ((d * u).totient * r) * (∏ p ∈ u.primeFactors, p)
            = (d * u).totient * ((∏ p ∈ u.primeFactors, p) * r) := by ring
        _ = (d * u).totient * (∏ p ∈ (d * u).primeFactors, p) := by rw [← hdu_rad]
        _ = d * u * ((∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ S, (p - 1))) := by
              rw [h1, hdu_phi_prod]
        _ = d * (u * (∏ p ∈ u.primeFactors, (p - 1))) * r.totient := by
              rw [← hr_phi]; ring
        _ = d * (u.totient * (∏ p ∈ u.primeFactors, p)) * r.totient := by rw [h2]
        _ = (d * u.totient * r.totient) * (∏ p ∈ u.primeFactors, p) := by ring
    exact Nat.eq_of_mul_eq_mul_right hru_pos hmul_eq
  have hu_bound : 12 * u * 2 ^ u.primeFactors.card < v * u.totient := by
    have hsq := totient_sq_lower_bound hu
    have hlt : (12 * u * 2 ^ u.primeFactors.card) ^ 2 < (v * u.totient) ^ 2 := by
      have hphi_pos : 0 < u.totient := Nat.totient_pos.mpr hu
      have h4320 : 4320 * u < v ^ 2 := by nlinarith
      calc
        (12 * u * 2 ^ u.primeFactors.card) ^ 2
            = 144 * u * (u * (2 ^ u.primeFactors.card) ^ 2) := by ring
        _ ≤ 144 * u * (30 * u.totient ^ 2) := Nat.mul_le_mul_left _ hsq
        _ = (4320 * u) * u.totient ^ 2 := by ring
        _ < v ^ 2 * u.totient ^ 2 := Nat.mul_lt_mul_of_pos_right h4320 (by positivity)
        _ = (v * u.totient) ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hlt
  have hr_bound : r * 2 ^ r.primeFactors.card ≤ 4 * (3 * (d - 1) * r.totient - r) :=
    factor_r_bound hd hrpos hrd (fun _ _ => by rw [hprime_r])
  have hsub_ok : r ≤ 3 * (d - 1) * r.totient := by
    have h1 : 1 ≤ r.totient := Nat.totient_pos.mpr hrpos
    have h2 : r ≤ d := Nat.le_of_dvd hdpos hrd
    have h3 : r ≤ 3 * (d - 1) := by omega
    calc
      r ≤ 3 * (d - 1) := h3
      _ = 3 * (d - 1) * 1 := (mul_one _).symm
      _ ≤ 3 * (d - 1) * r.totient := Nat.mul_le_mul_left _ h1
  have hkey : r * v * u.totient + 3 * r * u * (2 ^ u.primeFactors.card * 2 ^ r.primeFactors.card) <
      3 * (d - 1) * v * u.totient * r.totient := by
    have h1 : 12 * u * 2 ^ u.primeFactors.card * (r * 2 ^ r.primeFactors.card) <
        v * u.totient * (4 * (3 * (d - 1) * r.totient - r)) := by
      have hpos_r2 : 0 < r * 2 ^ r.primeFactors.card := Nat.mul_pos hrpos (by positivity)
      calc
        12 * u * 2 ^ u.primeFactors.card * (r * 2 ^ r.primeFactors.card)
            < v * u.totient * (r * 2 ^ r.primeFactors.card) :=
              Nat.mul_lt_mul_of_pos_right hu_bound hpos_r2
        _ ≤ v * u.totient * (4 * (3 * (d - 1) * r.totient - r)) :=
              Nat.mul_le_mul_left _ hr_bound
    have h2 : 4 * (3 * r * u * (2 ^ u.primeFactors.card * 2 ^ r.primeFactors.card)) <
        4 * (v * u.totient * (3 * (d - 1) * r.totient - r)) := by
      convert h1 using 1 <;> ring
    have h3 : 3 * r * u * (2 ^ u.primeFactors.card * 2 ^ r.primeFactors.card) <
        v * u.totient * (3 * (d - 1) * r.totient - r) := Nat.lt_of_mul_lt_mul_left h2
    have hmul_sub : v * u.totient * (3 * (d - 1) * r.totient - r) + r * v * u.totient =
        3 * (d - 1) * v * u.totient * r.totient := by
      rw [Nat.mul_sub_left_distrib]
      have hle : v * u.totient * r ≤ v * u.totient * (3 * (d - 1) * r.totient) :=
        Nat.mul_le_mul_left _ hsub_ok
      calc
        v * u.totient * (3 * (d - 1) * r.totient) - v * u.totient * r + r * v * u.totient
            = v * u.totient * (3 * (d - 1) * r.totient) - v * u.totient * r + v * u.totient * r := by
              ring_nf
        _ = v * u.totient * (3 * (d - 1) * r.totient) := Nat.sub_add_cancel hle
        _ = 3 * (d - 1) * v * u.totient * r.totient := by ring
    omega
  have hdv_sub : d * v - v = (d - 1) * v := by
    rw [Nat.sub_mul, one_mul]
  rw [hdv_sub, hcard_du, pow_add] at hmob
  have hscaled :
      r * d * v * u.totient + 3 * r * (d * u) * (2 ^ u.primeFactors.card * 2 ^ r.primeFactors.card) <
        3 * r * ((d - 1) * v * (d * u).totient) := by
    have hL : r * d * v * u.totient +
        3 * r * (d * u) * (2 ^ u.primeFactors.card * 2 ^ r.primeFactors.card) =
        d * (r * v * u.totient + 3 * r * u * (2 ^ u.primeFactors.card * 2 ^ r.primeFactors.card)) := by
      ring
    have hR : 3 * r * ((d - 1) * v * (d * u).totient) =
        d * (3 * (d - 1) * v * u.totient * r.totient) := by
      calc
        3 * r * ((d - 1) * v * (d * u).totient)
            = 3 * (d - 1) * v * ((d * u).totient * r) := by ring
        _ = 3 * (d - 1) * v * (d * u.totient * r.totient) := by rw [htot_rel]
        _ = d * (3 * (d - 1) * v * u.totient * r.totient) := by ring
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_left hkey hdpos
  have hmob3 :
      3 * r * ((d - 1) * v * (d * u).totient) ≤
        3 * r * (d * u * ((Ico v (d * v)).filter (Nat.Coprime (d * u))).card) +
          3 * r * (d * u) * (2 ^ u.primeFactors.card * 2 ^ r.primeFactors.card) := by
    have h := Nat.mul_le_mul_left (3 * r) hmob
    calc
      3 * r * ((d - 1) * v * (d * u).totient)
          ≤ 3 * r * (d * u * (((Ico v (d * v)).filter (Nat.Coprime (d * u))).card +
              2 ^ u.primeFactors.card * 2 ^ r.primeFactors.card)) := h
      _ = _ := by ring
  have hfinal_rd :
      (r * d) * (v * u.totient) <
        (r * d) * (3 * u * ((Ico v (d * v)).filter (Nat.Coprime (d * u))).card) := by
    have hlt : r * d * v * u.totient <
        3 * r * (d * u * ((Ico v (d * v)).filter (Nat.Coprime (d * u))).card) := by omega
    calc
      (r * d) * (v * u.totient) = r * d * v * u.totient := by ring
      _ < 3 * r * (d * u * ((Ico v (d * v)).filter (Nat.Coprime (d * u))).card) := hlt
      _ = (r * d) * (3 * u * ((Ico v (d * v)).filter (Nat.Coprime (d * u))).card) := by ring
  exact Nat.lt_of_mul_lt_mul_left hfinal_rd
