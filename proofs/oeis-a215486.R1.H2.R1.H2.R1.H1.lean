import OMAReductions.R_oeis_a215486_R1_H2_R1_H2_R1

/-!
# Proof of `oeis-a215486.R1.H2.R1.H2.R1.H1` (Cohen–Hagis 1980: `4 ≤ ω(n) ≤ 13`)

Proves that no odd squarefree composite integer `n ≥ 3` with `4 ≤ n.primeFactors.card ≤ 13`
satisfies `Nat.totient n ∣ (n - 1)`:
1. For `n - 1 = k * φ(n)`, `n` composite forces `2 ≤ k`, and `p, q ∣ n` forces `q % p ≠ 1`.
2. If `3 ∣ n`, every other prime factor is `≡ 2 (mod 3)`, so `φ(n) ≡ 2 (mod 3)` and
   `k ≡ 1 (mod 3)`, forcing `k ≥ 4`; yet the product of `p / (p - 1)` over `3` and the first
   `12` primes `≡ 2 (mod 3)` is `< 4`.
3. Thus `3 ∤ n`, and the first `13` primes `≥ 5` have `∏ p / (p - 1) < 3`, forcing `k = 2`.
4. Monotonic ratio upper bounds force `5, 7, 13, 17, 19 ∣ n`, and a certified branch-and-bound
   search over the remaining `≤ 8` prime factors (with exact `rem = 1` and `rem = 2` divisibility
   checks) eliminates all candidates.
-/

namespace OMA.P_oeis_a215486_R1_H2_R1_H2_R1_H1

open Finset

/-! ### Fast computable primality and certified list of primes below 940 -/

private def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDiv n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false else noDiv n 2 n

private lemma noDiv_eq_true_iff (n : ℕ) :
    ∀ (fuel d : ℕ), 2 ≤ d → n ≤ d + fuel →
      (noDiv n d fuel = true ↔ ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n)
  | 0, d, hd, hle => by
    simp only [noDiv, true_iff]
    intro k hdk hsq
    have h2k : 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    omega
  | fuel + 1, d, hd, hle => by
    unfold noDiv
    split_ifs with hgt hmod
    · simp only [true_iff]
      intro k hdk hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [false_iff, not_forall, not_not]
      exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)⟩
    · rw [noDiv_eq_true_iff n fuel (d + 1) (by omega) (by omega)]
      have hndiv : ¬ d ∣ n := fun hdiv => hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv))
      constructor
      · intro h k hdk hsq
        by_cases hkd : k = d
        · subst hkd; exact hndiv
        · exact h k (by omega) hsq
      · intro h k hdk hsq
        exact h k (by omega) hsq

private lemma isPrimeB_eq_true_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  split_ifs with hlt
  · simp only [false_iff]
    intro hp
    have := hp.two_le
    omega
  · rw [noDiv_eq_true_iff n n 2 (by omega) (by omega)]
    constructor
    · intro h
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmin_ge2 : 2 ≤ n.minFac := (Nat.minFac_prime hne1).two_le
      have hmin_sq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      exact h n.minFac hmin_ge2 hmin_sq (Nat.minFac_dvd n)
    · intro hp k hk hsq hdiv
      rcases hp.eq_one_or_self_of_dvd k hdiv with rfl | rfl
      · omega
      · have h2 : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
        omega

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
   331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
   613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
   709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
   821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
   919, 929, 937]

private def checkIncList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && checkIncList (b :: rest)

private lemma pairwise_lt_of_checkIncList :
    ∀ l : List ℕ, checkIncList l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [checkIncList, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrest := pairwise_lt_of_checkIncList (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, hrest⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp hrest).1 x hxr)

private def checkAllPrimeB : List ℕ → Bool
  | [] => true
  | p :: rest => isPrimeB p && decide (p < 940) && checkAllPrimeB rest

private lemma allPrime_of_checkAllPrimeB :
    ∀ l : List ℕ, checkAllPrimeB l = true → ∀ p ∈ l, p < 940 ∧ p.Prime
  | [], _, _, hp => by simp at hp
  | a :: rest, h, p, hp => by
    simp only [checkAllPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | hpr
    · exact ⟨h.1.2, (isPrimeB_eq_true_iff _).mp h.1.1⟩
    · exact allPrime_of_checkAllPrimeB rest h.2 p hpr

private def checkPrimesCov : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => false
  | lo, len, fuel + 1 =>
    if len == 0 then true
    else if len == 1 then !isPrimeB lo || decide (lo ∈ smallPrimes)
    else
      let half := len / 2
      checkPrimesCov lo half fuel && checkPrimesCov (lo + half) (len - half) fuel

private lemma checkPrimesCov_sound :
    ∀ (fuel lo len : ℕ), checkPrimesCov lo len fuel = true →
      ∀ q : ℕ, lo ≤ q → q < lo + len → q.Prime → q ∈ smallPrimes
  | 0, _, _, h, _, _, _, _ => by simp [checkPrimesCov] at h
  | fuel + 1, lo, len, h, q, hlo, hhi, hqp => by
    unfold checkPrimesCov at h
    split_ifs at h with h0 h1
    · simp only [beq_iff_eq] at h0; omega
    · simp only [beq_iff_eq] at h1
      have hq : q = lo := by omega
      subst hq
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      rcases h with hnp | hmem
      · exact absurd ((isPrimeB_eq_true_iff q).mpr hqp) (by simp [hnp])
      · exact hmem
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : q < lo + len / 2
      · exact checkPrimesCov_sound fuel lo (len / 2) h.1 q hlo hlt hqp
      · exact checkPrimesCov_sound fuel (lo + len / 2) (len - len / 2) h.2 q (by omega) (by omega) hqp

private lemma smallPrimes_inc : checkIncList smallPrimes = true := by decide
private lemma smallPrimes_all : checkAllPrimeB smallPrimes = true := by decide
private lemma smallPrimes_cov : checkPrimesCov 0 940 11 = true := by decide

private lemma smallPrimes_spec :
    (∀ p ∈ smallPrimes, p < 940 ∧ p.Prime) ∧
    (∀ q : ℕ, q < 940 → q.Prime → q ∈ smallPrimes) ∧
    smallPrimes.Pairwise (· < ·) :=
  ⟨allPrime_of_checkAllPrimeB smallPrimes smallPrimes_all,
   fun q hq hqp => checkPrimesCov_sound 11 0 940 smallPrimes_cov q (Nat.zero_le _) (by omega) hqp,
   pairwise_lt_of_checkIncList smallPrimes smallPrimes_inc⟩

/-! ### Admissibility and monotonic product upper bound -/

private def admB (chosen : List ℕ) (q : ℕ) : Bool :=
  chosen.all fun p => decide (q % p ≠ 1)

private lemma admB_eq_true_iff (chosen : List ℕ) (q : ℕ) :
    admB chosen q = true ↔ ∀ p ∈ chosen, q % p ≠ 1 := by
  simp [admB]

private def takeAdm (chosen : List ℕ) (lo rem : ℕ) : List ℕ :=
  (smallPrimes.filter fun p => decide (lo ≤ p) && admB chosen p).take rem

private def prodList : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * prodList xs

private def prodSub1List : List ℕ → ℕ
  | [] => 1
  | x :: xs => (x - 1) * prodSub1List xs

private lemma prodList_eq_prod (l : List ℕ) : prodList l = l.prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [prodList, ih]

private lemma prodSub1List_eq_prod (l : List ℕ) :
    prodSub1List l = (l.map fun x => x - 1).prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [prodSub1List, ih]

private lemma pairwise_lt_getElem {l : List ℕ} (hp : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i] < l[j] :=
  List.pairwise_iff_getElem.mp hp i j hi hj hij

private lemma pairwise_lt_le_of_le {l : List ℕ} (hp : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (pairwise_lt_getElem hp hi hj hlt).le

private lemma idx_le_of_prefix_mem {qs rs : List ℕ}
    (hqs : qs.Pairwise (· < ·)) (hrs : rs.Pairwise (· < ·))
    (hmem : ∀ x ∈ rs, ∀ y ∈ qs, x < y → x ∈ qs) :
    ∀ (i : ℕ) (hiq : i < qs.length) (hir : i < rs.length), qs[i] ≤ rs[i] := by
  intro i hiq hir
  by_contra hlt
  push Not at hlt
  have hsub : ∀ j (hj : j ≤ i), ∃ (k : ℕ) (hk : k < i),
      qs[k]'(lt_trans hk hiq) = rs[j]'(lt_of_le_of_lt hj hir) := by
    intro j hj
    have hrj_lt : rs[j]'(lt_of_le_of_lt hj hir) < qs[i] := by
      calc rs[j]'(lt_of_le_of_lt hj hir) ≤ rs[i] :=
            pairwise_lt_le_of_le hrs (lt_of_le_of_lt hj hir) hir hj
        _ < qs[i] := hlt
    have hrj_in : rs[j]'(lt_of_le_of_lt hj hir) ∈ qs :=
      hmem _ (List.getElem_mem _) _ (List.getElem_mem _) hrj_lt
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hrj_in
    have hki : k < i := by
      by_contra hge
      push Not at hge
      have := pairwise_lt_le_of_le hqs hiq hk hge
      omega
    exact ⟨k, hki, hkeq⟩
  choose f hf_lt hf_eq using hsub
  let g : Fin (i + 1) → Fin i := fun a => ⟨f a.1 (Nat.lt_succ_iff.mp a.2), hf_lt a.1 (Nat.lt_succ_iff.mp a.2)⟩
  have hginj : Function.Injective g := by
    intro a b hab
    have ha_le : a.1 ≤ i := Nat.lt_succ_iff.mp a.2
    have hb_le : b.1 ≤ i := Nat.lt_succ_iff.mp b.2
    have hfk : f a.1 ha_le = f b.1 hb_le := congrArg Fin.val hab
    have hreq : rs[a.1]'(lt_of_le_of_lt ha_le hir) = rs[b.1]'(lt_of_le_of_lt hb_le hir) := by
      rw [← hf_eq a.1 ha_le, ← hf_eq b.1 hb_le]
      congr 1
    by_contra hne
    have hval : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with h | h
    · exact (pairwise_lt_getElem hrs (lt_of_le_of_lt ha_le hir) (lt_of_le_of_lt hb_le hir) h).ne hreq
    · exact (pairwise_lt_getElem hrs (lt_of_le_of_lt hb_le hir) (lt_of_le_of_lt ha_le hir) h).ne hreq.symm
  have hcard := Fintype.card_le_of_injective g hginj
  simp at hcard

private lemma ratio_prod_le_of_pointwise :
    ∀ (qs rs : List ℕ) (hlen : rs.length ≤ qs.length),
      (∀ q ∈ qs, 2 ≤ q) → (∀ r ∈ rs, 2 ≤ r) →
      (∀ (i : ℕ) (hir : i < rs.length), qs[i]'(lt_of_lt_of_le hir hlen) ≤ rs[i]) →
      rs.prod * (qs.map fun x => x - 1).prod ≤ qs.prod * (rs.map fun x => x - 1).prod
  | [], [], _, _, _, _ => by simp
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | q :: qs, [], _, hq2, _, _ => by
    simp only [List.prod_nil, List.map_nil, one_mul, mul_one, List.prod_cons, List.map_cons]
    have h1 : ∀ l : List ℕ, (l.map fun x => x - 1).prod ≤ l.prod := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_le_mul (Nat.sub_le a 1) ih
    exact Nat.mul_le_mul (Nat.sub_le q 1) (h1 qs)
  | q :: qs, r :: rs, hlen, hq2, hr2, hle => by
    simp only [List.prod_cons, List.map_cons]
    have hqr : q ≤ r := hle 0 (by simp)
    have hq_ge2 : 2 ≤ q := hq2 q (List.mem_cons_self ..)
    have hr_ge2 : 2 ≤ r := hr2 r (List.mem_cons_self ..)
    have hstep : r * (q - 1) ≤ q * (r - 1) := by
      have : r * (q - 1) + r = r * q := by
        cases q with
        | zero => omega
        | succ q' => simp [Nat.mul_succ]
      have : q * (r - 1) + q = q * r := by
        cases r with
        | zero => omega
        | succ r' => simp [Nat.mul_succ]
      nlinarith
    have ih := ratio_prod_le_of_pointwise qs rs (by simp at hlen; omega)
      (fun x hx => hq2 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hr2 x (List.mem_cons_of_mem _ hx))
      (fun i hi => by
        have := hle (i + 1) (by simp; omega)
        simpa using this)
    calc (r * rs.prod) * ((q - 1) * (qs.map fun x => x - 1).prod)
        = (r * (q - 1)) * (rs.prod * (qs.map fun x => x - 1).prod) := by ring
      _ ≤ (q * (r - 1)) * (qs.prod * (rs.map fun x => x - 1).prod) := Nat.mul_le_mul hstep ih
      _ = (q * qs.prod) * ((r - 1) * (rs.map fun x => x - 1).prod) := by ring

private lemma prod_bound_of_takeAdm (chosen : List ℕ) (lo rem : ℕ)
    (hqs_len : (takeAdm chosen lo rem).length = rem)
    (R : Finset ℕ) (hR_card : R.card ≤ rem)
    (hR : ∀ r ∈ R, r.Prime ∧ lo ≤ r ∧ admB chosen r = true) :
    (∏ r ∈ R, r) * prodSub1List (takeAdm chosen lo rem) ≤
      prodList (takeAdm chosen lo rem) * (∏ r ∈ R, (r - 1)) := by
  set full := smallPrimes.filter fun p => decide (lo ≤ p) && admB chosen p
  set qs := full.take rem
  have hqs_len' : qs.length = rem := hqs_len
  have hqs_le_full : qs.length ≤ full.length := by
    rw [List.length_take]; exact Nat.min_le_right _ _
  change (∏ r ∈ R, r) * prodSub1List qs ≤ prodList qs * (∏ r ∈ R, (r - 1))
  have hfull_pw : full.Pairwise (· < ·) := smallPrimes_spec.2.2.filter _
  have hqs_pw : qs.Pairwise (· < ·) := hfull_pw.take
  set rs := R.sort (· ≤ ·)
  have hrs_le : rs.Pairwise (· ≤ ·) := R.pairwise_sort (· ≤ ·)
  have hrs_nd : rs.Nodup := R.sort_nodup (· ≤ ·)
  have hrs_pw : rs.Pairwise (· < ·) := (hrs_le.and hrs_nd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hrs_len : rs.length = R.card := R.length_sort (· ≤ ·)
  have hmem_rs : ∀ x, x ∈ rs ↔ x ∈ R := fun x => R.mem_sort (· ≤ ·)
  have hmem_qs : ∀ x ∈ rs, ∀ y ∈ qs, x < y → x ∈ qs := by
    intro x hxr y hyq hxy
    have hxR : x ∈ R := (hmem_rs x).mp hxr
    obtain ⟨hxp, hxlo, hxadm⟩ := hR x hxR
    have hy_full : y ∈ full := List.mem_of_mem_take hyq
    have hy_sp : y ∈ smallPrimes := (List.mem_filter.mp hy_full).1
    have hy940 : y < 940 := (smallPrimes_spec.1 y hy_sp).1
    have hx_sp : x ∈ smallPrimes := smallPrimes_spec.2.1 x (hxy.trans hy940) hxp
    have hx_full : x ∈ full := List.mem_filter.mpr ⟨hx_sp, by simp [hxlo, hxadm]⟩
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hyq
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hx_full
    have hj_full : j < full.length := lt_of_lt_of_le hj hqs_le_full
    have hyeq_full : full[j]'hj_full = y := by
      rw [← hjeq]; simp [qs]
    have hij : i < j := by
      by_contra hge
      push Not at hge
      have := pairwise_lt_le_of_le hfull_pw hj_full hi hge
      omega
    have hi_qs : i < qs.length := lt_trans hij hj
    have hxeq_qs : qs[i]'hi_qs = x := by
      simp [qs, hieq]
    rw [← hxeq_qs]
    exact List.getElem_mem hi_qs
  have hlen_le : rs.length ≤ qs.length := by omega
  have hpoint : ∀ (i : ℕ) (hir : i < rs.length), qs[i]'(lt_of_lt_of_le hir hlen_le) ≤ rs[i] :=
    fun i hir => idx_le_of_prefix_mem hqs_pw hrs_pw hmem_qs i (lt_of_lt_of_le hir hlen_le) hir
  have hqs_ge2 : ∀ q ∈ qs, 2 ≤ q := fun q hq =>
    (smallPrimes_spec.1 q (List.mem_filter.mp (List.mem_of_mem_take hq)).1).2.two_le
  have hrs_ge2 : ∀ r ∈ rs, 2 ≤ r := fun r hr => (hR r ((hmem_rs r).mp hr)).1.two_le
  have hratio := ratio_prod_le_of_pointwise qs rs hlen_le hqs_ge2 hrs_ge2 hpoint
  have hto : rs.toFinset = R := by ext x; simp [hmem_rs]
  have hprodR : ∏ r ∈ R, r = rs.prod := by
    rw [← hto, List.prod_toFinset (f := fun x => x) hrs_nd]
    simp
  have hprodR1 : ∏ r ∈ R, (r - 1) = (rs.map fun x => x - 1).prod := by
    rw [← hto, List.prod_toFinset (f := fun x => x - 1) hrs_nd]
  rw [prodList_eq_prod, prodSub1List_eq_prod, hprodR, hprodR1]
  exact hratio

private def underBound (chosen : List ℕ) (lo rem m phi_m k : ℕ) : Bool :=
  let qs := takeAdm chosen lo rem
  (qs.length == rem) && decide (m * prodList qs ≤ k * phi_m * prodSub1List qs)

private lemma mul_prod_le_of_underBound (chosen : List ℕ) (lo rem m phi_m k : ℕ)
    (h : underBound chosen lo rem m phi_m k = true)
    (R : Finset ℕ) (hR_card : R.card ≤ rem)
    (hR : ∀ r ∈ R, r.Prime ∧ lo ≤ r ∧ admB chosen r = true) :
    m * (∏ r ∈ R, r) ≤ k * phi_m * (∏ r ∈ R, (r - 1)) := by
  simp only [underBound, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hlen, hle⟩ := h
  have hb := prod_bound_of_takeAdm chosen lo rem hlen R hR_card hR
  have hpos : 0 < prodSub1List (takeAdm chosen lo rem) := by
    rw [prodSub1List_eq_prod]
    apply List.prod_pos
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hqp := (smallPrimes_spec.1 q (List.mem_filter.mp (List.mem_of_mem_take hq)).1).2.two_le
    omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc (m * ∏ r ∈ R, r) * prodSub1List (takeAdm chosen lo rem)
      = m * ((∏ r ∈ R, r) * prodSub1List (takeAdm chosen lo rem)) := by ring
    _ ≤ m * (prodList (takeAdm chosen lo rem) * ∏ r ∈ R, (r - 1)) := Nat.mul_le_mul_left m hb
    _ = (m * prodList (takeAdm chosen lo rem)) * ∏ r ∈ R, (r - 1) := by ring
    _ ≤ (k * phi_m * prodSub1List (takeAdm chosen lo rem)) * ∏ r ∈ R, (r - 1) :=
        Nat.mul_le_mul_right _ hle
    _ = (k * phi_m * ∏ r ∈ R, (r - 1)) * prodSub1List (takeAdm chosen lo rem) := by ring

/-! ### Core Lehmer properties for odd squarefree composite `n` -/

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp := hs q hq
      exact (Nat.coprime_primes hpp hqp).mpr (fun h => hp (h ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
      Nat.totient_prime hpp, ih hs]

private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hfac := Nat.prod_primeFactors_pow_factorization hn
  have h1 : ∀ p ∈ n.primeFactors, p ^ n.factorization p = p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p := hpp.factorization_pos_of_dvd hn hdvd
    have hle1 : n.factorization p ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h2 : p ^ 2 ∣ n := (hpp.pow_dvd_iff_le_factorization hn).mpr (by omega)
      have hunit := hsq p (by simpa [sq] using h2)
      exact hpp.ne_one (Nat.isUnit_iff.mp hunit)
    have heq : n.factorization p = 1 := by omega
    rw [heq, pow_one]
  calc ∏ p ∈ n.primeFactors, p = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        (Finset.prod_congr rfl h1).symm
    _ = n := hfac.symm

private lemma totient_lt_sub_one_of_not_prime {n : ℕ} (hn : 3 ≤ n) (hnp : ¬ n.Prime) :
    Nat.totient n < n - 1 := by
  have hne1 : n ≠ 1 := by omega
  have hmp : n.minFac.Prime := Nat.minFac_prime hne1
  have hm_ge2 : 2 ≤ n.minFac := hmp.two_le
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_lt : n.minFac < n := by
    have hle : n.minFac ≤ n := Nat.le_of_dvd (by omega) hm_dvd
    have hne : n.minFac ≠ n := fun h => hnp (h ▸ hmp)
    omega
  have hsub : (Finset.range n).filter n.Coprime ⊆ ((Finset.range n).erase 0).erase n.minFac := by
    intro k hk
    obtain ⟨hkr, hcop⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hkr⟩⟩
    · rintro rfl
      have hd : n.minFac ∣ Nat.gcd n n.minFac := Nat.dvd_gcd hm_dvd dvd_rfl
      rw [hcop.gcd_eq_one] at hd
      exact hmp.ne_one (Nat.dvd_one.mp hd)
    · rintro rfl
      have h1 : n = 1 := by simpa [Nat.Coprime] using hcop
      omega
  have hcard_le : Nat.totient n ≤ (((Finset.range n).erase 0).erase n.minFac).card := by
    dsimp only [Nat.totient]
    exact Finset.card_le_card hsub
  have h0mem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hmmem : n.minFac ∈ (Finset.range n).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hm_lt⟩
  rw [Finset.card_erase_of_mem hmmem, Finset.card_erase_of_mem h0mem, Finset.card_range] at hcard_le
  omega

private lemma no_mod_one {n : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hdvd : Nat.totient n ∣ n - 1) {p q : ℕ}
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) : q % p ≠ 1 := by
  intro hmod
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hp_dvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hq_ge2 : 2 ≤ q := hqp.two_le
  have hp_dvd_q1 : p ∣ q - 1 := by
    have hdiv := Nat.div_add_mod q p
    exact ⟨q / p, by omega⟩
  have hφ : Nat.totient n = ∏ r ∈ n.primeFactors, (r - 1) := by
    have := totient_prod_primes n.primeFactors (fun r hr => Nat.prime_of_mem_primeFactors hr)
    rwa [prod_primeFactors_eq_of_squarefree (by omega) hsq] at this
  have hq1_dvd_φ : q - 1 ∣ Nat.totient n := by
    rw [hφ]
    exact Finset.dvd_prod_of_mem (fun r => r - 1) hq
  have hp_dvd_n1 : p ∣ n - 1 := hp_dvd_q1.trans (hq1_dvd_φ.trans hdvd)
  have hp_dvd_1 : p ∣ 1 := by
    have := Nat.dvd_sub hp_dvd_n hp_dvd_n1
    rwa [show n - (n - 1) = 1 by omega] at this
  exact hpp.not_dvd_one hp_dvd_1

/-! ### Branch-and-bound checker for `k = 2` with `5, 7, 13, 17, 19 ∣ n` -/

private def HasSol (chosen : List ℕ) (lo rem m phi_m : ℕ) : Prop :=
  ∃ R : Finset ℕ,
    R.card ≤ rem ∧
    (∀ r ∈ R, r.Prime ∧ lo ≤ r ∧ admB chosen r = true ∧
      r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 > 1 ∧ r % 7 > 1 ∧ r % 13 > 1 ∧ r % 17 > 1 ∧ r % 19 > 1) ∧
    (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₂ % r₁ ≠ 1) ∧
    2 * phi_m * (∏ r ∈ R, (r - 1)) + 1 = m * (∏ r ∈ R, r)

private def checkCand (D m twoPhi p_lo p_hi p : ℕ) : Bool :=
  if p < p_lo || p > p_hi || D * p ≤ twoPhi then true
  else if p % 7 ≤ 1 || p % 13 ≤ 1 || p % 17 ≤ 1 || p % 19 ≤ 1 then true
  else (m * p - 1) % (D * p - twoPhi) != 0

private def checkOne30 (D m twoPhi p_lo p_hi base : ℕ) : Bool :=
  checkCand D m twoPhi p_lo p_hi (base + 7) &&
  checkCand D m twoPhi p_lo p_hi (base + 13) &&
  checkCand D m twoPhi p_lo p_hi (base + 17) &&
  checkCand D m twoPhi p_lo p_hi (base + 19) &&
  checkCand D m twoPhi p_lo p_hi (base + 23) &&
  checkCand D m twoPhi p_lo p_hi (base + 29)

private def checkRange (D m twoPhi p_lo p_hi : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => false
  | lo, len, fuel + 1 =>
    if len == 0 then true
    else if len == 1 then checkOne30 D m twoPhi p_lo p_hi (30 * lo)
    else
      let half := len / 2
      checkRange D m twoPhi p_lo p_hi lo half fuel &&
      checkRange D m twoPhi p_lo p_hi (lo + half) (len - half) fuel

private lemma checkRange_sound (D m twoPhi p_lo p_hi : ℕ) :
    ∀ (fuel lo len : ℕ), checkRange D m twoPhi p_lo p_hi lo len fuel = true →
      ∀ b : ℕ, lo ≤ b → b < lo + len → checkOne30 D m twoPhi p_lo p_hi (30 * b) = true
  | 0, _, _, h, _, _, _ => by simp [checkRange] at h
  | fuel + 1, lo, len, h, b, hlo, hhi => by
    unfold checkRange at h
    split_ifs at h with h0 h1
    · simp only [beq_iff_eq] at h0; omega
    · simp only [beq_iff_eq] at h1
      have : b = lo := by omega
      subst this; exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : b < lo + len / 2
      · exact checkRange_sound D m twoPhi p_lo p_hi fuel lo (len / 2) h.1 b hlo hlt
      · exact checkRange_sound D m twoPhi p_lo p_hi fuel (lo + len / 2) (len - len / 2)
          h.2 b (by omega) (by omega)

private lemma checkOne30_sound {D m twoPhi p_lo p_hi p : ℕ}
    (h30 : checkOne30 D m twoPhi p_lo p_hi (30 * (p / 30)) = true)
    (hp2 : p % 2 ≠ 0) (hp3 : p % 3 ≠ 0) (hp5 : p % 5 > 1) :
    checkCand D m twoPhi p_lo p_hi p = true := by
  simp only [checkOne30, Bool.and_eq_true] at h30
  have hdiv : 30 * (p / 30) + p % 30 = p := Nat.div_add_mod p 30
  have hmod : p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 17 ∨ p % 30 = 19 ∨
      p % 30 = 23 ∨ p % 30 = 29 := by
    have hlt30 : p % 30 < 30 := Nat.mod_lt p (by decide)
    interval_cases h : p % 30 <;> omega
  rcases hmod with hr | hr | hr | hr | hr | hr
  · rw [hr] at hdiv; rw [← hdiv]; exact h30.1.1.1.1.1
  · rw [hr] at hdiv; rw [← hdiv]; exact h30.1.1.1.1.2
  · rw [hr] at hdiv; rw [← hdiv]; exact h30.1.1.1.2
  · rw [hr] at hdiv; rw [← hdiv]; exact h30.1.1.2
  · rw [hr] at hdiv; rw [← hdiv]; exact h30.1.2
  · rw [hr] at hdiv; rw [← hdiv]; exact h30.2

private def checkRem2 (lo m phi_m : ℕ) : Bool :=
  let twoPhi := 2 * phi_m
  let D := twoPhi - m
  let p_lo := max lo (twoPhi / D + 1)
  let p_hi := (4 * phi_m - 1) / D
  if p_hi < p_lo then true
  else checkRange D m twoPhi p_lo p_hi (p_lo / 30) (p_hi / 30 - p_lo / 30 + 1) 12

private lemma no_sol_of_ge_m {chosen : List ℕ} {lo rem m phi_m : ℕ}
    (hm : 2 ≤ m) (hle : 2 * phi_m ≤ m) (hne : 2 * phi_m + 1 ≠ m) :
    ¬ HasSol chosen lo rem m phi_m := by
  rintro ⟨R, _, hR, _, heq⟩
  by_cases hneR : R.Nonempty
  · have hlt : ∏ r ∈ R, (r - 1) < ∏ r ∈ R, r := by
      apply Finset.prod_lt_prod_of_nonempty
      · intro r hr
        have := (hR r hr).1.two_le; omega
      · intro r hr
        have := (hR r hr).1.two_le; omega
      · exact hneR
    have hprod_ge : ∏ r ∈ R, (r - 1) + 1 ≤ ∏ r ∈ R, r := hlt
    have h1 : 2 * phi_m * (∏ r ∈ R, (r - 1)) ≤ m * (∏ r ∈ R, (r - 1)) :=
      Nat.mul_le_mul_right _ hle
    have h2 : m * (∏ r ∈ R, (r - 1)) + m ≤ m * (∏ r ∈ R, r) := by
      calc m * (∏ r ∈ R, (r - 1)) + m = m * ((∏ r ∈ R, (r - 1)) + 1) := by ring
        _ ≤ m * (∏ r ∈ R, r) := Nat.mul_le_mul_left m hprod_ge
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hneR
    subst hneR
    simp at heq
    exact hne heq

private lemma no_sol_card_zero {m phi_m : ℕ} (hgt : m < 2 * phi_m) :
    2 * phi_m * 1 + 1 ≠ m * 1 := by omega

private lemma no_sol_card_one {m phi_m q : ℕ} (hgt : m < 2 * phi_m)
    (hndiv : (m - 1) % (2 * phi_m - m) ≠ 0) :
    2 * phi_m * (q - 1) + 1 ≠ m * q := by
  intro heq
  have hq1 : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0; simp at heq
  set D := 2 * phi_m - m
  have hD_eq : D + m = 2 * phi_m := Nat.sub_add_cancel hgt.le
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at heq
  have hDq : D * (q - 1) = m - 1 := by
    zify [hq1, hm1] at hD_eq heq ⊢
    nlinarith
  have hdvd : D ∣ m - 1 := ⟨q - 1, hDq.symm⟩
  exact hndiv (Nat.mod_eq_zero_of_dvd hdvd)

private lemma checkRem2_sound {chosen : List ℕ} {lo m phi_m : ℕ}
    (hm : 2 ≤ m) (hgt : m < 2 * phi_m)
    (hndiv : (m - 1) % (2 * phi_m - m) ≠ 0)
    (hrem2 : checkRem2 lo m phi_m = true) :
    ¬ HasSol chosen lo 2 m phi_m := by
  rintro ⟨R, hcard, hR, _, heq⟩
  rcases Nat.lt_or_eq_of_le hcard with hlt2 | hcard2
  · interval_cases hc : R.card
    · rw [Finset.card_eq_zero] at hc; subst hc
      simp at heq; omega
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hc
      simp only [Finset.prod_singleton] at heq
      exact no_sol_card_one hgt hndiv heq
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard2
    have main_lt : ∀ a b : ℕ, a < b →
        (∀ r ∈ ({a, b} : Finset ℕ), r.Prime ∧ lo ≤ r ∧ admB chosen r = true ∧
          r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 > 1 ∧ r % 7 > 1 ∧ r % 13 > 1 ∧ r % 17 > 1 ∧ r % 19 > 1) →
        2 * phi_m * (∏ r ∈ ({a, b} : Finset ℕ), (r - 1)) + 1 =
          m * (∏ r ∈ ({a, b} : Finset ℕ), r) → False := by
      intro p q hlt hR' heq'
      have hpq' : p ≠ q := hlt.ne
      have hpmem : p ∈ ({p, q} : Finset ℕ) := by simp
      have hqmem : q ∈ ({p, q} : Finset ℕ) := by simp
      obtain ⟨hpp, hplo, _, hp2, hp3, hp5, hp7, hp13, hp17, hp19⟩ := hR' p hpmem
      obtain ⟨hqp, _, _, _, _, _, _, _, _, _⟩ := hR' q hqmem
      have hp_ge2 : 2 ≤ p := hpp.two_le
      have hq_ge2 : 2 ≤ q := hqp.two_le
      rw [Finset.prod_pair hpq', Finset.prod_pair hpq'] at heq'
      set twoPhi := 2 * phi_m
      set D := twoPhi - m
      have hD_pos : 0 < D := by omega
      have hD_eq : D + m = twoPhi := Nat.sub_add_cancel hgt.le
      have heq_mul : twoPhi * (p - 1) * (q - 1) + 1 = m * p * q := by
        simpa [twoPhi, mul_assoc] using heq'
      -- First show D * p > twoPhi (i.e. m * p < 2 * phi_m * (p - 1))
      have hDp_gt : twoPhi < D * p := by
        have hmp : m * p < twoPhi * (p - 1) := by
          by_contra hle
          push Not at hle
          have h1 : twoPhi * (p - 1) * (q - 1) ≤ m * p * (q - 1) :=
            Nat.mul_le_mul_right _ hle
          have h2 : m * p * (q - 1) + m * p = m * p * q := by
            cases q with
            | zero => omega
            | succ q' => simp [Nat.mul_succ]
          have hmp2 : 2 ≤ m * p := by nlinarith
          omega
        zify [(by omega : 1 ≤ p)] at hD_eq hmp ⊢
        nlinarith
      -- Next show D * p < 4 * phi_m
      have hDp_lt : D * p < 4 * phi_m := by
        have h1 : twoPhi * (p - 1) * (q - 1) < m * p * q := by omega
        have hqp_ineq : q * (p - 1) < p * (q - 1) := by
          zify [(by omega : 1 ≤ p), (by omega : 1 ≤ q)]
          nlinarith
        have h2 : twoPhi * (p - 1) * (p - 1) * (q - 1) < m * p * p * (q - 1) := by
          calc twoPhi * (p - 1) * (p - 1) * (q - 1)
              = (twoPhi * (p - 1) * (q - 1)) * (p - 1) := by ring
            _ < (m * p * q) * (p - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
            _ = m * p * (q * (p - 1)) := by ring
            _ < m * p * (p * (q - 1)) := Nat.mul_lt_mul_of_pos_left hqp_ineq (by nlinarith)
            _ = m * p * p * (q - 1) := by ring
        have h3 : twoPhi * (p - 1) * (p - 1) < m * p * p :=
          Nat.lt_of_mul_lt_mul_right h2
        have h4 : D * p * p < 2 * twoPhi * p := by
          zify [(by omega : 1 ≤ p)] at hD_eq h3 ⊢
          have hexp : (2 * (twoPhi : ℤ) * p - D * p * p) -
              ((m : ℤ) * p * p - twoPhi * (p - 1) * (p - 1)) = twoPhi := by
            linear_combination -(p : ℤ) * p * hD_eq
          linarith
        have h5 : D * p < 2 * twoPhi := Nat.lt_of_mul_lt_mul_right h4
        omega
      set p_lo := max lo (twoPhi / D + 1)
      set p_hi := (4 * phi_m - 1) / D
      have hp_ge_lo : p_lo ≤ p := by
        apply max_le hplo
        have : twoPhi / D < p := (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm]; exact hDp_gt)
        omega
      have hp_le_hi : p ≤ p_hi := by
        have h4 : D * p ≤ 4 * phi_m - 1 := by omega
        exact (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact h4)
      have hnotlt : ¬ p_hi < p_lo := by omega
      unfold checkRem2 at hrem2
      dsimp only at hrem2
      rw [if_neg hnotlt] at hrem2
      have hb_lo : p_lo / 30 ≤ p / 30 := Nat.div_le_div_right hp_ge_lo
      have hb_hi : p / 30 < p_lo / 30 + (p_hi / 30 - p_lo / 30 + 1) := by
        have := Nat.div_le_div_right (c := 30) hp_le_hi
        omega
      have h30 := checkRange_sound D m twoPhi p_lo p_hi 12 (p_lo / 30)
        (p_hi / 30 - p_lo / 30 + 1) hrem2 (p / 30) hb_lo hb_hi
      have hcand := checkOne30_sound h30 hp2 hp3 hp5
      unfold checkCand at hcand
      have hc1 : (p < p_lo || p > p_hi || D * p ≤ twoPhi) = false := by
        simp [show ¬ p < p_lo by omega, show ¬ p_hi < p by omega, show ¬ D * p ≤ twoPhi by omega]
      have hc2 : (p % 7 ≤ 1 || p % 13 ≤ 1 || p % 17 ≤ 1 || p % 19 ≤ 1) = false := by
        simp [show ¬ p % 7 ≤ 1 by omega, show ¬ p % 13 ≤ 1 by omega,
          show ¬ p % 17 ≤ 1 by omega, show ¬ p % 19 ≤ 1 by omega]
      rw [hc1, hc2] at hcand
      simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hcand
      have hdvd_eq : (D * p - twoPhi) * (q - 1) = m * p - 1 := by
        have hmp1 : 1 ≤ m * p := Nat.mul_pos (by omega) (by omega)
        zify [hDp_gt.le, (by omega : 1 ≤ p), (by omega : 1 ≤ q), hmp1] at hD_eq heq_mul ⊢
        linear_combination (q - 1 : ℤ) * (p : ℤ) * hD_eq + heq_mul
      exact hcand (Nat.mod_eq_zero_of_dvd ⟨q - 1, hdvd_eq.symm⟩)
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · exact main_lt p q h hR heq
    · exact main_lt q p h (by simpa [Finset.pair_comm] using hR)
        (by simpa [Finset.pair_comm] using heq)

private def goList (chosen : List ℕ) (rem m phi_m : ℕ) (sub : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], _ => false
  | p :: ps, lo =>
    if p < lo || !admB chosen p then goList chosen rem m phi_m sub ps lo
    else if underBound chosen p rem m phi_m 2 then true
    else sub p && goList chosen rem m phi_m sub ps (p + 1)

private def checkSearch (chosen : List ℕ) (lo : ℕ) : ℕ → ℕ → ℕ → Bool
  | rem, m, phi_m =>
    if 2 * phi_m ≤ m then
      2 * phi_m + 1 != m
    else
      let D := 2 * phi_m - m
      if (m - 1) % D == 0 then false
      else match rem with
        | 0 => true
        | 1 => true
        | 2 =>
          if underBound chosen lo 2 m phi_m 2 then true
          else checkRem2 lo m phi_m
        | r + 3 =>
          if underBound chosen lo (r + 3) m phi_m 2 then true
          else goList chosen (r + 3) m phi_m
            (fun p => checkSearch (p :: chosen) (p + 1) (r + 2) (m * p) (phi_m * (p - 1)))
            (smallPrimes.filter fun p => decide (lo ≤ p) && admB chosen p) lo

private lemma goList_sound (chosen : List ℕ) (rem m phi_m : ℕ) (sub : ℕ → Bool)
    (hsub : ∀ p, 2 ≤ p → sub p = true →
      ¬ HasSol (p :: chosen) (p + 1) (rem - 1) (m * p) (phi_m * (p - 1))) :
    ∀ (ps : List ℕ) (lo : ℕ),
      ps.Pairwise (· < ·) →
      (∀ p ∈ ps, p < 940 ∧ p.Prime) →
      (∀ q : ℕ, lo ≤ q → q < 940 → q.Prime → admB chosen q = true → q ∈ ps) →
      goList chosen rem m phi_m sub ps lo = true →
      ∀ R : Finset ℕ, R.Nonempty → R.card ≤ rem →
        (∀ r ∈ R, r.Prime ∧ lo ≤ r ∧ admB chosen r = true ∧
          r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 > 1 ∧ r % 7 > 1 ∧ r % 13 > 1 ∧ r % 17 > 1 ∧ r % 19 > 1) →
        (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₂ % r₁ ≠ 1) →
        2 * phi_m * (∏ r ∈ R, (r - 1)) + 1 ≠ m * (∏ r ∈ R, r)
  | [], _, _, _, _, hgo, _, _, _, _, _, _ => by simp [goList] at hgo
  | p :: ps, lo, hpw, hps_lt, hcov, hgo, R, hRne, hcard, hR, hmod, heq => by
    obtain ⟨hp_lt_rest, hps_pw⟩ := List.pairwise_cons.mp hpw
    have hp940 : p < 940 := (hps_lt p (List.mem_cons_self ..)).1
    have hpp : p.Prime := (hps_lt p (List.mem_cons_self ..)).2
    have hps_lt' : ∀ x ∈ ps, x < 940 ∧ x.Prime :=
      fun x hx => hps_lt x (List.mem_cons_of_mem _ hx)
    unfold goList at hgo
    split_ifs at hgo with hskip hunder
    · apply goList_sound chosen rem m phi_m sub hsub ps lo hps_pw hps_lt' ?_ hgo R hRne hcard hR hmod heq
      intro q hqlo hq940 hqp hqadm
      have hqin := hcov q hqlo hq940 hqp hqadm
      rcases List.mem_cons.mp hqin with rfl | hqps
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hskip
        rcases hskip with h1 | h2
        · omega
        · rw [hqadm] at h2; simp at h2
      · exact hqps
    · set rmin := R.min' hRne
      have hrmin_mem : rmin ∈ R := Finset.min'_mem R hRne
      have hp_le_rmin : p ≤ rmin := by
        by_contra hlt
        push Not at hlt
        have hr_in := hcov rmin (hR rmin hrmin_mem).2.1 (lt_trans hlt hp940)
          (hR rmin hrmin_mem).1 (hR rmin hrmin_mem).2.2.1
        rcases List.mem_cons.mp hr_in with h1 | h2
        · omega
        · have := hp_lt_rest rmin h2
          omega
      have hR_ge_p : ∀ r ∈ R, r.Prime ∧ p ≤ r ∧ admB chosen r = true := fun r hr =>
        ⟨(hR r hr).1, hp_le_rmin.trans (Finset.min'_le R r hr), (hR r hr).2.2.1⟩
      have hbd := mul_prod_le_of_underBound chosen p rem m phi_m 2 hunder R hcard hR_ge_p
      omega
    · simp only [Bool.and_eq_true] at hgo
      set rmin := R.min' hRne
      have hrmin_mem : rmin ∈ R := Finset.min'_mem R hRne
      have hp_le_rmin : p ≤ rmin := by
        by_contra hlt
        push Not at hlt
        have hr_in := hcov rmin (hR rmin hrmin_mem).2.1 (lt_trans hlt hp940)
          (hR rmin hrmin_mem).1 (hR rmin hrmin_mem).2.2.1
        rcases List.mem_cons.mp hr_in with h1 | h2
        · omega
        · have := hp_lt_rest rmin h2
          omega
      rcases hp_le_rmin.eq_or_lt with hpeq | hplt
      · have hpR : p ∈ R := hpeq ▸ hrmin_mem
        apply hsub p hpp.two_le hgo.1
        refine ⟨R.erase p, ?_, ?_, ?_, ?_⟩
        · have := Finset.card_erase_of_mem hpR
          have hpos : 0 < R.card := Finset.card_pos.mpr hRne
          omega
        · intro r hr
          obtain ⟨hrne, hrR⟩ := Finset.mem_erase.mp hr
          have hle_r : rmin ≤ r := Finset.min'_le R r hrR
          have hinfo := hR r hrR
          refine ⟨hinfo.1, by omega, ?_, hinfo.2.2.2⟩
          rw [admB_eq_true_iff]
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hmod c hpR r hrR
          · exact (admB_eq_true_iff chosen r).mp hinfo.2.2.1 c hc'
        · intro r₁ hr₁ r₂ hr₂
          exact hmod r₁ (Finset.mem_of_mem_erase hr₁) r₂ (Finset.mem_of_mem_erase hr₂)
        · have hp1 : ∏ r ∈ R, r = p * ∏ r ∈ R.erase p, r :=
            (Finset.mul_prod_erase R (fun r => r) hpR).symm
          have hp2 : ∏ r ∈ R, (r - 1) = (p - 1) * ∏ r ∈ R.erase p, (r - 1) :=
            (Finset.mul_prod_erase R (fun r => r - 1) hpR).symm
          rw [hp1, hp2] at heq
          linarith
      · apply goList_sound chosen rem m phi_m sub hsub ps (p + 1) hps_pw hps_lt' ?_ hgo.2 R hRne hcard ?_ hmod heq
        · intro q hqlo hq940 hqp hqadm
          have hplo : lo ≤ p := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hskip
            omega
          have hqin := hcov q (by omega) hq940 hqp hqadm
          rcases List.mem_cons.mp hqin with rfl | hqps
          · omega
          · exact hqps
        · intro r hr
          have hle_r : rmin ≤ r := Finset.min'_le R r hr
          have hinfo := hR r hr
          exact ⟨hinfo.1, by omega, hinfo.2.2⟩

private lemma checkSearch_sound :
    ∀ (rem : ℕ) (chosen : List ℕ) (lo m phi_m : ℕ),
      2 ≤ m →
      checkSearch chosen lo rem m phi_m = true →
      ¬ HasSol chosen lo rem m phi_m
  | rem, chosen, lo, m, phi_m, hm, h => by
    unfold checkSearch at h
    by_cases hle : 2 * phi_m ≤ m
    · rw [if_pos hle] at h
      simp only [bne_iff_ne, ne_eq] at h
      exact no_sol_of_ge_m hm hle h
    · rw [if_neg hle] at h
      dsimp only at h
      by_cases hdiv : ((m - 1) % (2 * phi_m - m) == 0) = true
      · rw [if_pos hdiv] at h
        exact absurd h (by decide)
      · rw [if_neg hdiv] at h
        have hgt : m < 2 * phi_m := by omega
        have hndiv : (m - 1) % (2 * phi_m - m) ≠ 0 := by
          intro h0
          exact hdiv (beq_iff_eq.mpr h0)
        cases rem with
        | zero =>
          rintro ⟨R, hcard, _, _, heq⟩
          have hR0 : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
          subst hR0; simp at heq; omega
        | succ r1 =>
          cases r1 with
          | zero =>
            rintro ⟨R, hcard, _, _, heq⟩
            interval_cases hc : R.card
            · rw [Finset.card_eq_zero] at hc; subst hc; simp at heq; omega
            · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hc
              simp only [Finset.prod_singleton] at heq
              exact no_sol_card_one hgt hndiv heq
          | succ r2 =>
            cases r2 with
            | zero =>
              dsimp only at h
              by_cases hunder : underBound chosen lo 2 m phi_m 2 = true
              · rintro ⟨R, hcard, hR, _, heq⟩
                have hbd := mul_prod_le_of_underBound chosen lo 2 m phi_m 2 hunder R hcard
                  (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1, (hR r hr).2.2.1⟩)
                omega
              · rw [if_neg hunder] at h
                exact checkRem2_sound hm hgt hndiv h
            | succ r =>
              dsimp only at h
              by_cases hunder : underBound chosen lo (r + 3) m phi_m 2 = true
              · rintro ⟨R, hcard, hR, _, heq⟩
                have hbd := mul_prod_le_of_underBound chosen lo (r + 3) m phi_m 2 hunder R hcard
                  (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1, (hR r hr).2.2.1⟩)
                omega
              · rw [if_neg hunder] at h
                rintro ⟨R, hcard, hR, hmod, heq⟩
                by_cases hRne : R.Nonempty
                · exact goList_sound chosen (r + 3) m phi_m
                    (fun p => checkSearch (p :: chosen) (p + 1) (r + 2) (m * p) (phi_m * (p - 1)))
                    (fun p hp2 hsub => checkSearch_sound (r + 2) (p :: chosen) (p + 1) (m * p)
                      (phi_m * (p - 1)) (by nlinarith) hsub)
                    (smallPrimes.filter fun p => decide (lo ≤ p) && admB chosen p) lo
                    (smallPrimes_spec.2.2.filter _)
                    (fun p hp => smallPrimes_spec.1 p (List.mem_filter.mp hp).1)
                    (fun q hqlo hq940 hqp hqadm =>
                      List.mem_filter.mpr ⟨smallPrimes_spec.2.1 q hq940 hqp, by simp [hqlo, hqadm]⟩)
                    h R hRne hcard hR hmod heq
                · rw [Finset.not_nonempty_iff_eq_empty] at hRne
                  subst hRne; simp at heq; omega

/-! ### Splitting the branch-and-bound verification into fast `decide` chunks -/

private lemma branch_split {chosen : List ℕ} {lo rem m phi_m p : ℕ}
    (hp_prime : p.Prime) (hp940 : p < 940) (hp_lo : lo ≤ p)
    (hnone_below : ∀ q : ℕ, lo ≤ q → q < p → q.Prime → admB chosen q = false)
    (hwith : ¬ HasSol (p :: chosen) (p + 1) (rem - 1) (m * p) (phi_m * (p - 1)))
    (hwithout : ¬ HasSol chosen (p + 1) rem m phi_m)
    (hgt : m < 2 * phi_m) :
    ¬ HasSol chosen lo rem m phi_m := by
  rintro ⟨R, hcard, hR, hmod, heq⟩
  by_cases hRne : R.Nonempty
  · set rmin := R.min' hRne
    have hrmin_mem : rmin ∈ R := Finset.min'_mem R hRne
    have hp_le : p ≤ rmin := by
      by_contra hlt
      push Not at hlt
      have hbad := hnone_below rmin (hR rmin hrmin_mem).2.1 hlt (hR rmin hrmin_mem).1
      rw [(hR rmin hrmin_mem).2.2.1] at hbad
      simp at hbad
    rcases hp_le.eq_or_lt with hpeq | hplt
    · have hpR : p ∈ R := hpeq ▸ hrmin_mem
      apply hwith
      refine ⟨R.erase p, ?_, ?_, ?_, ?_⟩
      · have := Finset.card_erase_of_mem hpR
        have hpos : 0 < R.card := Finset.card_pos.mpr hRne
        omega
      · intro r hr
        obtain ⟨hrne, hrR⟩ := Finset.mem_erase.mp hr
        have hle_r : rmin ≤ r := Finset.min'_le R r hrR
        have hinfo := hR r hrR
        refine ⟨hinfo.1, by omega, ?_, hinfo.2.2.2⟩
        rw [admB_eq_true_iff]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hmod c hpR r hrR
        · exact (admB_eq_true_iff chosen r).mp hinfo.2.2.1 c hc'
      · intro r₁ hr₁ r₂ hr₂
        exact hmod r₁ (Finset.mem_of_mem_erase hr₁) r₂ (Finset.mem_of_mem_erase hr₂)
      · have hp1 : ∏ r ∈ R, r = p * ∏ r ∈ R.erase p, r :=
          (Finset.mul_prod_erase R (fun r => r) hpR).symm
        have hp2 : ∏ r ∈ R, (r - 1) = (p - 1) * ∏ r ∈ R.erase p, (r - 1) :=
          (Finset.mul_prod_erase R (fun r => r - 1) hpR).symm
        rw [hp1, hp2] at heq
        linarith
    · apply hwithout
      refine ⟨R, hcard, fun r hr => ?_, hmod, heq⟩
      have hle_r : rmin ≤ r := Finset.min'_le R r hr
      have hinfo := hR r hr
      exact ⟨hinfo.1, by omega, hinfo.2.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hRne
    subst hRne; simp at heq; omega

private lemma no_adm_between {chosen : List ℕ} {lo hi : ℕ}
    (h : ((smallPrimes.filter fun q => decide (lo ≤ q) && decide (q < hi) && admB chosen q).isEmpty) = true)
    (hhi : hi ≤ 940) :
    ∀ q : ℕ, lo ≤ q → q < hi → q.Prime → admB chosen q = false := by
  intro q hlo hqlt hqp
  by_contra hne
  have hadm : admB chosen q = true := by
    cases hc : admB chosen q
    · exact absurd hc hne
    · rfl
  have hmem : q ∈ smallPrimes.filter fun q => decide (lo ≤ q) && decide (q < hi) && admB chosen q :=
    List.mem_filter.mpr ⟨smallPrimes_spec.2.1 q (lt_of_lt_of_le hqlt hhi) hqp, by simp [hlo, hqlt, hadm]⟩
  have hnil : (smallPrimes.filter fun q => decide (lo ≤ q) && decide (q < hi) && admB chosen q) = [] := by
    cases hl : (smallPrimes.filter fun q => decide (lo ≤ q) && decide (q < hi) && admB chosen q)
    · rfl
    · rw [hl] at h; simp at h
  rw [hnil] at hmem
  simp at hmem

private lemma no_sol_under {chosen : List ℕ} {lo rem m phi_m : ℕ}
    (h : underBound chosen lo rem m phi_m 2 = true) :
    ¬ HasSol chosen lo rem m phi_m := by
  rintro ⟨R, hcard, hR, _, heq⟩
  have hbd := mul_prod_le_of_underBound chosen lo rem m phi_m 2 h R hcard
    (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1, (hR r hr).2.2.1⟩)
  omega

private lemma sub_37 :
    ¬ HasSol [37, 5, 7, 13, 17, 19] 38 7 (146965 * 37) (82944 * 36) :=
  checkSearch_sound 7 _ 38 _ _ (by decide) (by decide)

private lemma sub_23_59 :
    ¬ HasSol [59, 23, 5, 7, 13, 17, 19] 60 6 (146965 * 23 * 59) (82944 * 22 * 58) :=
  checkSearch_sound 6 _ 60 _ _ (by decide) (by decide)

private lemma sub_23_67 :
    ¬ HasSol [67, 23, 5, 7, 13, 17, 19] 68 6 (146965 * 23 * 67) (82944 * 22 * 66) :=
  checkSearch_sound 6 _ 68 _ _ (by decide) (by decide)

private lemma sub_23_37_67 :
    ¬ HasSol [67, 37, 23, 5, 7, 13, 17, 19] 68 5
      (146965 * 23 * 37 * 67) (82944 * 22 * 36 * 66) :=
  checkSearch_sound 5 _ 68 _ _ (by decide) (by decide)

private lemma sub_23_37_73 :
    ¬ HasSol [73, 37, 23, 5, 7, 13, 17, 19] 74 5
      (146965 * 23 * 37 * 73) (82944 * 22 * 36 * 72) :=
  checkSearch_sound 5 _ 74 _ _ (by decide) (by decide)

private lemma sub_23_37_83 :
    ¬ HasSol [83, 37, 23, 5, 7, 13, 17, 19] 84 5
      (146965 * 23 * 37 * 83) (82944 * 22 * 36 * 82) :=
  checkSearch_sound 5 _ 84 _ _ (by decide) (by decide)

private lemma sub_23_37_89 :
    ¬ HasSol [89, 37, 23, 5, 7, 13, 17, 19] 90 5
      (146965 * 23 * 37 * 89) (82944 * 22 * 36 * 88) :=
  checkSearch_sound 5 _ 90 _ _ (by decide) (by decide)

private lemma sub_23_37_59_67_p (p : ℕ) (h : checkSearch (p :: [67, 59, 37, 23, 5, 7, 13, 17, 19])
    (p + 1) 3 (146965 * 23 * 37 * 59 * 67 * p) (82944 * 22 * 36 * 58 * 66 * (p - 1)) = true)
    (hp : 1 ≤ p) :
    ¬ HasSol (p :: [67, 59, 37, 23, 5, 7, 13, 17, 19]) (p + 1) 3
      (146965 * 23 * 37 * 59 * 67 * p) (82944 * 22 * 36 * 58 * 66 * (p - 1)) :=
  checkSearch_sound 3 _ (p + 1) _ _ (by nlinarith) h

private lemma sub_23_37_59_67_73 :
    ¬ HasSol [73, 67, 59, 37, 23, 5, 7, 13, 17, 19] 74 3
      (146965 * 23 * 37 * 59 * 67 * 73) (82944 * 22 * 36 * 58 * 66 * 72) :=
  sub_23_37_59_67_p 73 (by decide) (by decide)

private lemma sub_23_37_59_67_83 :
    ¬ HasSol [83, 67, 59, 37, 23, 5, 7, 13, 17, 19] 84 3
      (146965 * 23 * 37 * 59 * 67 * 83) (82944 * 22 * 36 * 58 * 66 * 82) :=
  sub_23_37_59_67_p 83 (by decide) (by decide)

private lemma sub_23_37_59_67_89 :
    ¬ HasSol [89, 67, 59, 37, 23, 5, 7, 13, 17, 19] 90 3
      (146965 * 23 * 37 * 59 * 67 * 89) (82944 * 22 * 36 * 58 * 66 * 88) :=
  sub_23_37_59_67_p 89 (by decide) (by decide)

private lemma sub_23_37_59_67_97 :
    ¬ HasSol [97, 67, 59, 37, 23, 5, 7, 13, 17, 19] 98 3
      (146965 * 23 * 37 * 59 * 67 * 97) (82944 * 22 * 36 * 58 * 66 * 96) :=
  sub_23_37_59_67_p 97 (by decide) (by decide)

private lemma sub_23_37_59_67_107 :
    ¬ HasSol [107, 67, 59, 37, 23, 5, 7, 13, 17, 19] 108 3
      (146965 * 23 * 37 * 59 * 67 * 107) (82944 * 22 * 36 * 58 * 66 * 106) :=
  sub_23_37_59_67_p 107 (by decide) (by decide)

private lemma sub_23_37_59_67_109 :
    ¬ HasSol [109, 67, 59, 37, 23, 5, 7, 13, 17, 19] 110 3
      (146965 * 23 * 37 * 59 * 67 * 109) (82944 * 22 * 36 * 58 * 66 * 108) :=
  sub_23_37_59_67_p 109 (by decide) (by decide)

private lemma sub_23_37_59_67_163 :
    ¬ HasSol [163, 67, 59, 37, 23, 5, 7, 13, 17, 19] 164 3
      (146965 * 23 * 37 * 59 * 67 * 163) (82944 * 22 * 36 * 58 * 66 * 162) :=
  sub_23_37_59_67_p 163 (by decide) (by decide)

private lemma sub_23_37_59_67_167 :
    ¬ HasSol [167, 67, 59, 37, 23, 5, 7, 13, 17, 19] 168 3
      (146965 * 23 * 37 * 59 * 67 * 167) (82944 * 22 * 36 * 58 * 66 * 166) :=
  sub_23_37_59_67_p 167 (by decide) (by decide)

private lemma sub_23_37_59_67_173 :
    ¬ HasSol [173, 67, 59, 37, 23, 5, 7, 13, 17, 19] 174 3
      (146965 * 23 * 37 * 59 * 67 * 173) (82944 * 22 * 36 * 58 * 66 * 172) :=
  sub_23_37_59_67_p 173 (by decide) (by decide)

private lemma sub_23_37_59_67_179 :
    ¬ HasSol [179, 67, 59, 37, 23, 5, 7, 13, 17, 19] 180 3
      (146965 * 23 * 37 * 59 * 67 * 179) (82944 * 22 * 36 * 58 * 66 * 178) :=
  sub_23_37_59_67_p 179 (by decide) (by decide)

private lemma sub_23_37_59_67_193 :
    ¬ HasSol [193, 67, 59, 37, 23, 5, 7, 13, 17, 19] 194 3
      (146965 * 23 * 37 * 59 * 67 * 193) (82944 * 22 * 36 * 58 * 66 * 192) :=
  sub_23_37_59_67_p 193 (by decide) (by decide)

private lemma sub_23_37_59_67_199 :
    ¬ HasSol [199, 67, 59, 37, 23, 5, 7, 13, 17, 19] 200 3
      (146965 * 23 * 37 * 59 * 67 * 199) (82944 * 22 * 36 * 58 * 66 * 198) :=
  sub_23_37_59_67_p 199 (by decide) (by decide)

private lemma sub_23_37_59_67 :
    ¬ HasSol [67, 59, 37, 23, 5, 7, 13, 17, 19] 68 4
      (146965 * 23 * 37 * 59 * 67) (82944 * 22 * 36 * 58 * 66) := by
  refine branch_split (p := 73) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_73 ?_ (by decide)
  refine branch_split (p := 83) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_83 ?_ (by decide)
  refine branch_split (p := 89) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_89 ?_ (by decide)
  refine branch_split (p := 97) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_97 ?_ (by decide)
  refine branch_split (p := 107) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_107 ?_ (by decide)
  refine branch_split (p := 109) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_109 ?_ (by decide)
  refine branch_split (p := 163) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_163 ?_ (by decide)
  refine branch_split (p := 167) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_167 ?_ (by decide)
  refine branch_split (p := 173) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_173 ?_ (by decide)
  refine branch_split (p := 179) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_179 ?_ (by decide)
  refine branch_split (p := 193) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_193 ?_ (by decide)
  refine branch_split (p := 199) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67_199 ?_ (by decide)
  exact no_sol_under (by decide)

private lemma sub_23_37_59_73 :
    ¬ HasSol [73, 59, 37, 23, 5, 7, 13, 17, 19] 74 4
      (146965 * 23 * 37 * 59 * 73) (82944 * 22 * 36 * 58 * 72) :=
  checkSearch_sound 4 _ 74 _ _ (by decide) (by decide)

private lemma sub_23_37_59_83 :
    ¬ HasSol [83, 59, 37, 23, 5, 7, 13, 17, 19] 84 4
      (146965 * 23 * 37 * 59 * 83) (82944 * 22 * 36 * 58 * 82) :=
  checkSearch_sound 4 _ 84 _ _ (by decide) (by decide)

private lemma sub_23_37_59_89 :
    ¬ HasSol [89, 59, 37, 23, 5, 7, 13, 17, 19] 90 4
      (146965 * 23 * 37 * 59 * 89) (82944 * 22 * 36 * 58 * 88) :=
  checkSearch_sound 4 _ 90 _ _ (by decide) (by decide)

private lemma sub_23_37_59_97 :
    ¬ HasSol [97, 59, 37, 23, 5, 7, 13, 17, 19] 98 4
      (146965 * 23 * 37 * 59 * 97) (82944 * 22 * 36 * 58 * 96) :=
  checkSearch_sound 4 _ 98 _ _ (by decide) (by decide)

private lemma sub_23_37_59_107 :
    ¬ HasSol [107, 59, 37, 23, 5, 7, 13, 17, 19] 108 4
      (146965 * 23 * 37 * 59 * 107) (82944 * 22 * 36 * 58 * 106) :=
  checkSearch_sound 4 _ 108 _ _ (by decide) (by decide)

private lemma sub_23_37_59_109 :
    ¬ HasSol [109, 59, 37, 23, 5, 7, 13, 17, 19] 110 4
      (146965 * 23 * 37 * 59 * 109) (82944 * 22 * 36 * 58 * 108) :=
  checkSearch_sound 4 _ 110 _ _ (by decide) (by decide)

private lemma sub_23_37_59 :
    ¬ HasSol [59, 37, 23, 5, 7, 13, 17, 19] 60 5
      (146965 * 23 * 37 * 59) (82944 * 22 * 36 * 58) := by
  refine branch_split (p := 67) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_67 ?_ (by decide)
  refine branch_split (p := 73) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_73 ?_ (by decide)
  refine branch_split (p := 83) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_83 ?_ (by decide)
  refine branch_split (p := 89) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_89 ?_ (by decide)
  refine branch_split (p := 97) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_97 ?_ (by decide)
  refine branch_split (p := 107) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_107 ?_ (by decide)
  refine branch_split (p := 109) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59_109 ?_ (by decide)
  exact no_sol_under (by decide)

private lemma sub_23_37 :
    ¬ HasSol [37, 23, 5, 7, 13, 17, 19] 38 6
      (146965 * 23 * 37) (82944 * 22 * 36) := by
  refine branch_split (p := 59) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_59 ?_ (by decide)
  refine branch_split (p := 67) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_67 ?_ (by decide)
  refine branch_split (p := 73) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_73 ?_ (by decide)
  refine branch_split (p := 83) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_83 ?_ (by decide)
  refine branch_split (p := 89) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37_89 ?_ (by decide)
  exact no_sol_under (by decide)

private lemma sub_23 :
    ¬ HasSol [23, 5, 7, 13, 17, 19] 24 7 (146965 * 23) (82944 * 22) := by
  refine branch_split (p := 37) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_37 ?_ (by decide)
  refine branch_split (p := 59) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_59 ?_ (by decide)
  refine branch_split (p := 67) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23_67 ?_ (by decide)
  exact no_sol_under (by decide)

private lemma no_sol_base :
    ¬ HasSol [5, 7, 13, 17, 19] 23 8 146965 82944 := by
  refine branch_split (p := 23) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_23 ?_ (by decide)
  refine branch_split (p := 37) (by norm_num) (by decide) (by decide)
    (no_adm_between (by decide) (by decide)) sub_37 ?_ (by decide)
  exact no_sol_under (by decide)

/-! ### Main theorem -/

private lemma force_prime {S : Finset ℕ} (chosen : List ℕ) (lo rem m phi_m p : ℕ)
    (hS : ∀ r ∈ S, r.Prime) (hcard : S.card ≤ rem)
    (hlo : ∀ r ∈ S, lo ≤ r) (hadm : ∀ r ∈ S, admB chosen r = true)
    (heq : 2 * phi_m * (∏ r ∈ S, (r - 1)) + 1 = m * (∏ r ∈ S, r))
    (hnone : ∀ q : ℕ, lo ≤ q → q < p → q.Prime → admB chosen q = false)
    (hunder : underBound chosen (p + 1) rem m phi_m 2 = true) :
    p ∈ S := by
  by_contra hpS
  have hge : ∀ r ∈ S, r.Prime ∧ p + 1 ≤ r ∧ admB chosen r = true := by
    intro r hr
    refine ⟨hS r hr, ?_, hadm r hr⟩
    by_contra hlt
    push Not at hlt
    have hrne : r ≠ p := fun h => hpS (h ▸ hr)
    have hbad := hnone r (hlo r hr) (by omega) (hS r hr)
    rw [hadm r hr] at hbad
    simp at hbad
  have hbd := mul_prod_le_of_underBound chosen (p + 1) rem m phi_m 2 hunder S hcard hge
  omega

private lemma ub_elim3 : underBound [3] 5 12 3 2 4 = true := by decide
private lemma ub_elim_k3 : underBound [] 5 13 1 1 3 = true := by decide
private lemma ub_force5 : underBound [] 6 13 1 1 2 = true := by decide
private lemma ub_force7 : underBound [5] 8 12 5 4 2 = true := by decide
private lemma ub_force13 : underBound [7, 5] 14 11 (5 * 7) (4 * 6) 2 = true := by decide
private lemma ub_force17 : underBound [13, 7, 5] 18 10 (5 * 7 * 13) (4 * 6 * 12) 2 = true := by decide
private lemma ub_force19 :
    underBound [17, 13, 7, 5] 20 9 (5 * 7 * 13 * 17) (4 * 6 * 12 * 16) 2 = true := by decide

private lemma nab_5 :
    ((smallPrimes.filter fun q => decide (5 ≤ q) && decide (q < 5) && admB [] q).isEmpty) = true := by
  decide
private lemma nab_7 :
    ((smallPrimes.filter fun q => decide (6 ≤ q) && decide (q < 7) && admB [5] q).isEmpty) = true := by
  decide
private lemma nab_13 :
    ((smallPrimes.filter fun q => decide (8 ≤ q) && decide (q < 13) && admB [7, 5] q).isEmpty) = true := by
  decide
private lemma nab_17 :
    ((smallPrimes.filter fun q => decide (14 ≤ q) && decide (q < 17) && admB [13, 7, 5] q).isEmpty) = true := by
  decide
private lemma nab_19 :
    ((smallPrimes.filter fun q => decide (18 ≤ q) && decide (q < 19) && admB [17, 13, 7, 5] q).isEmpty) = true := by
  decide

private lemma prime_ge23 {r : ℕ} (hrp : r.Prime) (hlo : 18 ≤ r) (hne19 : r ≠ 19) : 23 ≤ r := by
  by_contra hlt
  have : r = 18 ∨ r = 20 ∨ r = 21 ∨ r = 22 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> norm_num at hrp

private lemma mod_gt_one_of_ne {r q : ℕ} (h0 : r % q ≠ 0) (h1 : r % q ≠ 1) : r % q > 1 := by
  omega

private lemma finish_from_S3 (S3 : Finset ℕ) (hS3_card : S3.card ≤ 10)
    (hprime : ∀ r ∈ S3, r.Prime) (hS3_lo : ∀ r ∈ S3, 14 ≤ r)
    (hS3_adm : ∀ r ∈ S3, admB [13, 7, 5] r = true)
    (hmod1 : ∀ p ∈ S3, ∀ q ∈ S3, q % p ≠ 1)
    (hS3_eq : 2 * (4 * 6 * 12) * (∏ r ∈ S3, (r - 1)) + 1 = (5 * 7 * 13) * (∏ r ∈ S3, r)) :
    False := by
  have h17S3 : 17 ∈ S3 :=
    force_prime [13, 7, 5] 14 10 (5 * 7 * 13) (4 * 6 * 12) 17
      hprime hS3_card hS3_lo hS3_adm hS3_eq
      (no_adm_between nab_17 (by decide)) ub_force17
  set S4 := S3.erase 17
  have hS4_card : S4.card ≤ 9 := by
    have h := Finset.card_erase_of_mem h17S3; change S4.card = S3.card - 1 at h; omega
  have hS4_lo : ∀ r ∈ S4, 18 ≤ r := by
    intro r hr
    obtain ⟨hne, hr3⟩ := Finset.mem_erase.mp hr
    have hrp := hprime r hr3
    have hlo3 := hS3_lo r hr3
    by_contra hlt
    have : r = 14 ∨ r = 15 ∨ r = 16 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at hrp
  have hS4_adm : ∀ r ∈ S4, admB [17, 13, 7, 5] r = true := by
    intro r hr
    have hr3 := Finset.mem_of_mem_erase hr
    have hm := (admB_eq_true_iff [13, 7, 5] r).mp (hS3_adm r hr3)
    simp [admB, hmod1 17 h17S3 r hr3, hm 13 (by simp), hm 7 (by simp), hm 5 (by simp)]
  have hS4_eq : 2 * (4 * 6 * 12 * 16) * (∏ r ∈ S4, (r - 1)) + 1 =
      (5 * 7 * 13 * 17) * (∏ r ∈ S4, r) := by
    have e1 := (Finset.mul_prod_erase S3 (fun r => r) h17S3).symm
    have e2 := (Finset.mul_prod_erase S3 (fun r => r - 1) h17S3).symm
    rw [e1, e2] at hS3_eq
    calc 2 * (4 * 6 * 12 * 16) * (∏ r ∈ S4, (r - 1)) + 1
        = 2 * (4 * 6 * 12) * ((17 - 1) * ∏ r ∈ S4, (r - 1)) + 1 := by ring
      _ = (5 * 7 * 13) * (17 * ∏ r ∈ S4, r) := hS3_eq
      _ = (5 * 7 * 13 * 17) * (∏ r ∈ S4, r) := by ring
  have h19S4 : 19 ∈ S4 :=
    force_prime [17, 13, 7, 5] 18 9 (5 * 7 * 13 * 17) (4 * 6 * 12 * 16) 19
      (fun r hr => hprime r (Finset.mem_of_mem_erase hr))
      hS4_card hS4_lo hS4_adm hS4_eq
      (no_adm_between nab_19 (by decide)) ub_force19
  have h19S3 : 19 ∈ S3 := Finset.mem_of_mem_erase h19S4
  set S5 := S4.erase 19
  have hS5_card : S5.card ≤ 8 := by
    have h := Finset.card_erase_of_mem h19S4; change S5.card = S4.card - 1 at h; omega
  have hS5_mem : ∀ r ∈ S5, r ∈ S3 := fun r hr =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have hS5_eq : 2 * 82944 * (∏ r ∈ S5, (r - 1)) + 1 = 146965 * (∏ r ∈ S5, r) := by
    have e1 := (Finset.mul_prod_erase S4 (fun r => r) h19S4).symm
    have e2 := (Finset.mul_prod_erase S4 (fun r => r - 1) h19S4).symm
    rw [e1, e2] at hS4_eq
    calc 2 * 82944 * (∏ r ∈ S5, (r - 1)) + 1
        = 2 * (4 * 6 * 12 * 16) * ((19 - 1) * ∏ r ∈ S5, (r - 1)) + 1 := by ring
      _ = (5 * 7 * 13 * 17) * (19 * ∏ r ∈ S5, r) := hS4_eq
      _ = 146965 * (∏ r ∈ S5, r) := by ring
  apply no_sol_base
  refine ⟨S5, hS5_card, ?_, fun r₁ hr₁ r₂ hr₂ => hmod1 r₁ (hS5_mem r₁ hr₁) r₂ (hS5_mem r₂ hr₂), hS5_eq⟩
  intro r hr
  have hr3 := hS5_mem r hr
  have hrp := hprime r hr3
  have hr4 := Finset.mem_of_mem_erase hr
  have hne19 : r ≠ 19 := (Finset.mem_erase.mp hr).1
  have hlo4 := hS4_lo r hr4
  have hge23 : 23 ≤ r := prime_ge23 hrp hlo4 hne19
  have hm := (admB_eq_true_iff [13, 7, 5] r).mp (hS3_adm r hr3)
  have hndiv_p : ∀ q : ℕ, q.Prime → q < 23 → r % q ≠ 0 := by
    intro q hqp hq23 h0
    have hqr : q ∣ r := Nat.dvd_of_mod_eq_zero h0
    have heq := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
    exact Nat.ne_of_lt (lt_of_lt_of_le hq23 hge23) heq
  have hp2 : r % 2 ≠ 0 := hndiv_p 2 (by norm_num) (by decide)
  have hp3 : r % 3 ≠ 0 := hndiv_p 3 (by norm_num) (by decide)
  have hp5 : r % 5 > 1 := mod_gt_one_of_ne (hndiv_p 5 (by norm_num) (by decide)) (hm 5 (by simp))
  have hp7 : r % 7 > 1 := mod_gt_one_of_ne (hndiv_p 7 (by norm_num) (by decide)) (hm 7 (by simp))
  have hp13 : r % 13 > 1 := mod_gt_one_of_ne (hndiv_p 13 (by norm_num) (by decide)) (hm 13 (by simp))
  have hp17 : r % 17 > 1 :=
    mod_gt_one_of_ne (hndiv_p 17 (by norm_num) (by decide)) (hmod1 17 h17S3 r hr3)
  have hp19 : r % 19 > 1 :=
    mod_gt_one_of_ne (hndiv_p 19 (by norm_num) (by decide)) (hmod1 19 h19S3 r hr3)
  refine ⟨hrp, hge23, ?_, hp2, hp3, hp5, hp7, hp13, hp17, hp19⟩
  simp [admB, hm 5 (by simp), hm 7 (by simp), hm 13 (by simp),
    hmod1 17 h17S3 r hr3, hmod1 19 h19S3 r hr3]

private lemma finish_from_k2 (S : Finset ℕ) (hc13 : S.card ≤ 13)
    (hprime : ∀ r ∈ S, r.Prime) (hge5 : ∀ r ∈ S, 5 ≤ r)
    (hmod1 : ∀ p ∈ S, ∀ q ∈ S, q % p ≠ 1)
    (h2eq : 2 * 1 * (∏ r ∈ S, (r - 1)) + 1 = 1 * (∏ r ∈ S, r)) : False := by
  have h5 : 5 ∈ S :=
    force_prime [] 5 13 1 1 5 hprime hc13 hge5
      (fun _ _ => by simp [admB]) h2eq
      (no_adm_between nab_5 (by decide)) ub_force5
  set S1 := S.erase 5
  have hS1_card : S1.card ≤ 12 := by
    have h := Finset.card_erase_of_mem h5; change S1.card = S.card - 1 at h; omega
  have hS1_lo : ∀ r ∈ S1, 6 ≤ r := by
    intro r hr; obtain ⟨hne, hrS⟩ := Finset.mem_erase.mp hr; have := hge5 r hrS; omega
  have hS1_adm : ∀ r ∈ S1, admB [5] r = true := by
    intro r hr; obtain ⟨_, hrS⟩ := Finset.mem_erase.mp hr; simp [admB, hmod1 5 h5 r hrS]
  have hS1_eq : 2 * 4 * (∏ r ∈ S1, (r - 1)) + 1 = 5 * (∏ r ∈ S1, r) := by
    have e1 := (Finset.mul_prod_erase S (fun r => r) h5).symm
    have e2 := (Finset.mul_prod_erase S (fun r => r - 1) h5).symm
    rw [e1, e2] at h2eq
    calc 2 * 4 * (∏ r ∈ S1, (r - 1)) + 1
        = 2 * 1 * ((5 - 1) * ∏ r ∈ S1, (r - 1)) + 1 := by ring
      _ = 1 * (5 * ∏ r ∈ S1, r) := h2eq
      _ = 5 * (∏ r ∈ S1, r) := by ring
  have h7S1 : 7 ∈ S1 :=
    force_prime [5] 6 12 5 4 7
      (fun r hr => hprime r (Finset.mem_of_mem_erase hr))
      hS1_card hS1_lo hS1_adm hS1_eq
      (no_adm_between nab_7 (by decide)) ub_force7
  have h7 : 7 ∈ S := Finset.mem_of_mem_erase h7S1
  set S2 := S1.erase 7
  have hS2_card : S2.card ≤ 11 := by
    have h := Finset.card_erase_of_mem h7S1; change S2.card = S1.card - 1 at h; omega
  have hS2_lo : ∀ r ∈ S2, 8 ≤ r := by
    intro r hr
    obtain ⟨hne, hr1⟩ := Finset.mem_erase.mp hr
    have hrp := hprime r (Finset.mem_of_mem_erase hr1)
    have hne6 : r ≠ 6 := by rintro rfl; norm_num at hrp
    have := hS1_lo r hr1
    omega
  have hS2_adm : ∀ r ∈ S2, admB [7, 5] r = true := by
    intro r hr
    have hrS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
    simp [admB, hmod1 7 h7 r hrS, hmod1 5 h5 r hrS]
  have hS2_eq : 2 * (4 * 6) * (∏ r ∈ S2, (r - 1)) + 1 = (5 * 7) * (∏ r ∈ S2, r) := by
    have e1 := (Finset.mul_prod_erase S1 (fun r => r) h7S1).symm
    have e2 := (Finset.mul_prod_erase S1 (fun r => r - 1) h7S1).symm
    rw [e1, e2] at hS1_eq
    calc 2 * (4 * 6) * (∏ r ∈ S2, (r - 1)) + 1
        = 2 * 4 * ((7 - 1) * ∏ r ∈ S2, (r - 1)) + 1 := by ring
      _ = 5 * (7 * ∏ r ∈ S2, r) := hS1_eq
      _ = (5 * 7) * (∏ r ∈ S2, r) := by ring
  have h13S2 : 13 ∈ S2 :=
    force_prime [7, 5] 8 11 (5 * 7) (4 * 6) 13
      (fun r hr => hprime r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
      hS2_card hS2_lo hS2_adm hS2_eq
      (no_adm_between nab_13 (by decide)) ub_force13
  have h13 : 13 ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h13S2)
  set S3 := S2.erase 13
  have hS3_card : S3.card ≤ 10 := by
    have h := Finset.card_erase_of_mem h13S2; change S3.card = S2.card - 1 at h; omega
  have hS3_mem : ∀ r ∈ S3, r ∈ S := fun r hr =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
  have hS3_lo : ∀ r ∈ S3, 14 ≤ r := by
    intro r hr
    obtain ⟨hne, hr2⟩ := Finset.mem_erase.mp hr
    have hrS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr2)
    have hrp := hprime r hrS
    have hlo2 := hS2_lo r hr2
    have hm5 := hmod1 5 h5 r hrS
    by_contra hlt
    have : r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · norm_num at hrp
    · norm_num at hrp
    · norm_num at hrp
    · exact hm5 (by decide)
    · norm_num at hrp
  have hS3_adm : ∀ r ∈ S3, admB [13, 7, 5] r = true := by
    intro r hr
    have hrS := hS3_mem r hr
    simp [admB, hmod1 13 h13 r hrS, hmod1 7 h7 r hrS, hmod1 5 h5 r hrS]
  have hS3_eq : 2 * (4 * 6 * 12) * (∏ r ∈ S3, (r - 1)) + 1 = (5 * 7 * 13) * (∏ r ∈ S3, r) := by
    have e1 := (Finset.mul_prod_erase S2 (fun r => r) h13S2).symm
    have e2 := (Finset.mul_prod_erase S2 (fun r => r - 1) h13S2).symm
    rw [e1, e2] at hS2_eq
    calc 2 * (4 * 6 * 12) * (∏ r ∈ S3, (r - 1)) + 1
        = 2 * (4 * 6) * ((13 - 1) * ∏ r ∈ S3, (r - 1)) + 1 := by ring
      _ = (5 * 7) * (13 * ∏ r ∈ S3, r) := hS2_eq
      _ = (5 * 7 * 13) * (∏ r ∈ S3, r) := by ring
  exact finish_from_S3 S3 hS3_card (fun r hr => hprime r (hS3_mem r hr)) hS3_lo hS3_adm
    (fun p hp q hq => hmod1 p (hS3_mem p hp) q (hS3_mem q hq)) hS3_eq

theorem prove_H1 : OMA.R_oeis_a215486_R1_H2_R1_H2_R1.H1 := by
  intro n hn3 hodd hnp hsq hc4 hc13 hmod0
  have hdvd : Nat.totient n ∣ n - 1 := Nat.dvd_of_mod_eq_zero hmod0
  obtain ⟨k, hk_eq'⟩ := hdvd
  have hk_eq : n - 1 = k * Nat.totient n := by rw [mul_comm]; exact hk_eq'
  have hφ_pos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  have hφ_lt : Nat.totient n < n - 1 := totient_lt_sub_one_of_not_prime hn3 hnp
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    interval_cases k
    · simp at hk_eq; omega
    · simp at hk_eq; omega
  have hn_prod : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq_of_squarefree (by omega) hsq
  have hφ_prod : ∏ p ∈ n.primeFactors, (p - 1) = Nat.totient n := by
    have := totient_prod_primes n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [hn_prod] at this
    exact this.symm
  have hpf_odd : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by
      rintro rfl
      have h2n : 2 ∣ n := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨t, ht⟩ := hodd
      omega
    have := hpp.two_le
    omega
  have hmod1 : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % p ≠ 1 :=
    fun p hp q hq => no_mod_one hn3 hsq ⟨k, hk_eq'⟩ hp hq
  -- Step 1: Eliminate 3 | n
  have h3_not_mem : 3 ∉ n.primeFactors := by
    intro h3
    set R := n.primeFactors.erase 3
    have hR_mod3 : ∀ p ∈ R, (p - 1) % 3 = 1 := by
      intro p hp
      obtain ⟨hne3, hpS⟩ := Finset.mem_erase.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpS
      have hp3 : p % 3 ≠ 0 := by
        intro h0
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hpp).mp h3p).symm
      have hp1 : p % 3 ≠ 1 := hmod1 3 h3 p hpS
      have := hpp.two_le
      omega
    have hprod_mod3 : (∏ p ∈ R, (p - 1)) % 3 = 1 := by
      have : ∀ s : Finset ℕ, (∀ p ∈ s, (p - 1) % 3 = 1) → (∏ p ∈ s, (p - 1)) % 3 = 1 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Nat.mul_mod, hs a (mem_insert_self a s),
            ih (fun p hp => hs p (mem_insert_of_mem hp))]
      exact this R hR_mod3
    have hφ_split : Nat.totient n = 2 * ∏ p ∈ R, (p - 1) := by
      rw [← hφ_prod, ← Finset.mul_prod_erase n.primeFactors (fun p => p - 1) h3]
    have hφ_mod3 : Nat.totient n % 3 = 2 := by
      rw [hφ_split, Nat.mul_mod, hprod_mod3]
    have h3n : 3 ∣ n := Nat.dvd_of_mem_primeFactors h3
    have hn1_mod3 : (n - 1) % 3 = 2 := by omega
    have hk_mod3 : k % 3 = 1 := by
      have h := congrArg (· % 3) hk_eq
      rw [Nat.mul_mod, hφ_mod3, hn1_mod3] at h
      omega
    have hk_ge4 : 4 ≤ k := by omega
    have hn_split : n = 3 * ∏ p ∈ R, p := by
      rw [← hn_prod, ← Finset.mul_prod_erase n.primeFactors (fun p => p) h3]
    have hR_card : R.card ≤ 12 := by
      have h := Finset.card_erase_of_mem h3
      change R.card = n.primeFactors.card - 1 at h
      omega
    have hR_info : ∀ r ∈ R, r.Prime ∧ 5 ≤ r ∧ admB [3] r = true := by
      intro r hr
      obtain ⟨hne3, hrS⟩ := Finset.mem_erase.mp hr
      have hrp := Nat.prime_of_mem_primeFactors hrS
      have hr3 := hpf_odd r hrS
      have hne4 : r ≠ 4 := by rintro rfl; norm_num at hrp
      refine ⟨hrp, by omega, ?_⟩
      simp [admB, hmod1 3 h3 r hrS]
    have hbd := mul_prod_le_of_underBound [3] 5 12 3 2 4 ub_elim3 R hR_card hR_info
    have hlt : 4 * (2 * ∏ r ∈ R, (r - 1)) < 3 * ∏ r ∈ R, r := by
      rw [← hφ_split, ← hn_split]
      have : 4 * Nat.totient n ≤ k * Nat.totient n := Nat.mul_le_mul_right _ hk_ge4
      omega
    omega
  -- Step 2: Prove k = 2
  have hge5 : ∀ p ∈ n.primeFactors, 5 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h3 := hpf_odd p hp
    have hne3 : p ≠ 3 := fun h => h3_not_mem (h ▸ hp)
    have hne4 : p ≠ 4 := by rintro rfl; norm_num at hpp
    omega
  have hk_eq2 : k = 2 := by
    by_contra hne2
    have hk_ge3 : 3 ≤ k := by omega
    have hbd := mul_prod_le_of_underBound [] 5 13 1 1 3 ub_elim_k3 n.primeFactors hc13
      (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, hge5 r hr, by simp [admB]⟩)
    rw [one_mul, mul_one, hn_prod, hφ_prod] at hbd
    have : 3 * Nat.totient n ≤ k * Nat.totient n := Nat.mul_le_mul_right _ hk_ge3
    omega
  have h2eq : 2 * 1 * (∏ r ∈ n.primeFactors, (r - 1)) + 1 = 1 * (∏ r ∈ n.primeFactors, r) := by
    rw [hn_prod, hφ_prod, mul_one, one_mul]
    rw [hk_eq2] at hk_eq
    omega
  exact finish_from_k2 n.primeFactors hc13 (fun r hr => Nat.prime_of_mem_primeFactors hr)
    hge5 hmod1 h2eq

end OMA.P_oeis_a215486_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a215486_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a215486_R1_H2_R1_H2_R1_H1.prove_H1
