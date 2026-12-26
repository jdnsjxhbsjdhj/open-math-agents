import OMAReductions.R_oeis_a213536_R1

-- Reduction oeis-a213536.R1.H1.R1 of step oeis-a213536.R1.H1
-- Credit: @MonMothma1ABY

/-!
Write d for the increment and call a(n-1) = 2n+10 a hit.
* A composite increment has a nearby predecessor, in a window controlled
  by the increment itself. The preceding jump divides an explicit offset.
* For a hit, the companion need only be tested on short runs starting
  at a nonunit jump t. The tests after t use just a(t) and integer gcds.
* Away from a hit the updated offset is at least 4d-5. A return at s
  forces s+10 ≥ 4d. In particular a bound on successive hit ratios would
  suffice to eliminate the third case.
The three conditions are necessary as well as jointly sufficient.
-/

namespace OMA.R_oeis_a213536_R1_H1_R1
open OMA.S_oeis_a213536

def H1 : Prop :=
  ∀ n t : ℕ, 9 ≤ n → IsRecord n → 2 ≤ t → t < n → d t ≠ 1 →
    n ≤ t + 2 * (d n).sqrt → (∀ k, t < k → k < n → d k = 1) →
    d t ∣ a (n-1) + 1 - (if t % 2 = 0 then n+5 else n+1) →
    (d n).Prime

def H2 : Prop :=
  ∀ t n : ℕ, 2 ≤ t → d t ≠ 1 → 15 ≤ n → t < n → a t = t+n+11 →
    n ≤ t + max 13 ((n+9).sqrt - 8) →
    (∀ k, t < k → k < n →
      (if k % 2 = 0 then Nat.gcd (k+5) (n+5) else Nat.gcd (k+1) (n+9)) = 1) →
    (n+9).Prime

def H3 : Prop :=
  ∀ n : ℕ, 9 ≤ n → IsRecord n → 4*d n ≤ a n - (n+6) + 5 →
    (∀ s : ℕ, n ≤ s → a (s-1) = 2*s+10 → 4*d n ≤ s+10) →
    (d n+4).Prime

lemma at_n {n : ℕ} (hn : 2 ≤ n) : a n = a (n-1) + d n ∧
    d n = Nat.gcd (if n % 2 = 0 then n+5 else n+1) (a (n-1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold d
  rw [show j+2-1=j+1 by omega, a, Nat.add_sub_cancel_left]
  split <;> exact ⟨rfl,rfl⟩

lemma dpos {n : ℕ} (hn : 2 ≤ n) : 0 < d n := by
  rw [(at_n hn).2]
  exact Nat.gcd_pos_of_pos_left _ (by split <;> omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a213536.R1.lean (via LTS Wiki)
-- Credit: @Mapika
/-- Direct-index version of the invariant in the parent reduction. -/
lemma lower {n : ℕ} (hn : 2 ≤ n) : 2*n+10 ≤ a (n-1) ∧ a (n-1) % 2 = n % 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    obtain ⟨hs,hg⟩ := at_n hn
    have odd : d n % 2 = 1 := by
      by_contra h
      have dvd : 2 ∣ d n := Nat.dvd_of_mod_eq_zero (by omega)
      rw [hg] at dvd
      have left := dvd.trans (Nat.gcd_dvd_left _ _)
      have right := dvd.trans (Nat.gcd_dvd_right _ _)
      split at left <;> omega
    rw [Nat.add_sub_cancel]
    by_cases h : a (n-1) = 2*n+10
    · have := (Benstock.fundamental_record hn h).2
      omega
    · omega

/-- If p divides this jump, then the previous 2p jumps cannot all be 1.
Otherwise the gcd arguments 2p steps earlier would both be divisible by p. -/
lemma divisor_window {n p : ℕ} (hp : 1 < p) (hdiv : p ∣ d n) (hroom : 2 + 2*p ≤ n) :
    ∃ t : ℕ, 2 ≤ t ∧ n ≤ t + 2*p ∧ t < n ∧ d t ≠ 1 := by
  let u := n - 2*p
  have hu : 2 ≤ u := by omega
  have hun : u < n := by omega
  by_contra hnone
  have hone (k : ℕ) (hk : u ≤ k) (hkn : k < n) : d k = 1 := by
    by_contra h
    exact hnone ⟨k, by omega, by omega, hkn, h⟩
  have hline (k : ℕ) (hk : u ≤ k) (hkn : k ≤ n) :
      a (k-1) + u = a (u-1) + k := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have h := hone k hk (by omega)
      unfold d at h
      have := ih (by omega)
      rw [Nat.add_sub_cancel]
      omega
  have ha : a (u-1) + 2*p = a (n-1) := by
    have := hline n hun.le le_rfl
    omega
  have hg : (if u % 2 = 0 then u+5 else u+1) + 2*p = (if n % 2 = 0 then n+5 else n+1) := by
    rw [show u % 2 = n % 2 by omega]
    split <;> omega
  rw [(at_n (n := n) (by omega)).2] at hdiv
  have hleft := hdiv.trans (Nat.gcd_dvd_left _ _)
  have hright := hdiv.trans (Nat.gcd_dvd_right _ _)
  rw [← hg] at hleft
  rw [← ha] at hright
  have huDiv : p ∣ d u := by
    rw [(at_n hu).2]
    exact Nat.dvd_gcd ((Nat.dvd_add_iff_left (Nat.dvd_mul_left p 2)).mpr hleft)
      ((Nat.dvd_add_iff_left (Nat.dvd_mul_left p 2)).mpr hright)
  rw [hone u le_rfl hun] at huDiv
  exact hp.ne' (Nat.eq_one_of_dvd_one huDiv)

/-- A composite jump forces a nonunit jump in the preceding square-root window. -/
lemma composite_jump {n : ℕ} (hn : 9 ≤ n) (hd : 1 < d n) (hc : ¬ (d n).Prime) :
    ∃ t : ℕ, 2 ≤ t ∧ n ≤ t + 2 * (d n).sqrt ∧ t < n ∧ d t ≠ 1 := by
  let p := (d n).minFac
  have hp : 1 < p := (Nat.minFac_prime (show d n ≠ 1 by omega)).one_lt
  have hsq : p ^ 2 ≤ d n := Nat.minFac_sq_le_self (by omega) hc
  have hroot : p ≤ (d n).sqrt := Nat.le_sqrt'.mpr hsq
  have hdn : d n ≤ n + 5 := by
    rw [(at_n (n := n) (by omega)).2]
    have h := Nat.le_of_dvd (show 0 < (if n % 2 = 0 then n+5 else n+1) by split <;> omega)
      (Nat.gcd_dvd_left ((if n % 2 = 0 then n+5 else n+1)) (a (n - 1)))
    exact h.trans (by split <;> omega)
  have hroom : 2 + 2 * p ≤ n := by
    by_cases h : p ≤ 3
    · omega
    have h4 : 4 ≤ p := by omega
    nlinarith
  obtain ⟨t, ht, htn, hlt, hne⟩ := divisor_window hp (Nat.minFac_dvd (d n)) hroom
  exact ⟨t, ht, by omega, hlt, hne⟩

/-- Off the fundamental line, subtracting the gcd argument leaves an odd
multiple of the jump strictly larger than the jump, hence at least three times it. -/
lemma far_jump {n : ℕ} (hn : 2 ≤ n) (h : a (n-1) ≠ 2*n+10) :
    4 * d n ≤ a n - (n+6) + 5 := by
  obtain ⟨lo, parity⟩ := lower hn
  obtain ⟨step, gd⟩ := at_n hn
  let u := if n % 2 = 0 then n+5 else n+1
  change d n = Nat.gcd u (a (n-1)) at gd
  have hu : 0 < u ∧ n+1 ≤ u ∧ 2*u < a (n-1) ∧ (a (n-1)-u) % 2 = 1 := by
    unfold u
    split <;> omega
  have le : d n ≤ u := by rw [gd]; exact Nat.gcd_le_left _ hu.1
  have dvd : d n ∣ a (n-1) - u := by
    rw [gd]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  obtain ⟨k, hk⟩ := dvd
  have big : 3 ≤ k := by
    by_contra! small
    interval_cases k <;> omega
  have := Nat.mul_le_mul_left (d n) big
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a213536.R1.lean (via LTS Wiki)
-- Credit: @Mapika
-- Adapted from @Mapika's odd_shift and local_test in reductions/oeis-a213536.R1.lean.
/-- A composite upper member at a fundamental index forces a nonunit jump
in the previous max(13, floor(sqrt(n+9)) - 8) steps. -/
lemma companion {n : ℕ} (hn : 15 ≤ n) (hit : a (n-1) = 2*n+10) (hc : ¬(n+9).Prime) :
    ∃ t : ℕ, 2 ≤ t ∧ n ≤ t + max 13 ((n+9).sqrt - 8) ∧ t < n ∧ d t ≠ 1 := by
  have hpar := (lower (n := n) (by omega)).2
  have heven : n % 2 = 0 := by omega
  let p := (n + 9).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n + 9 := Nat.minFac_dvd _
  have hpq : p ≤ (n + 9).sqrt :=
    Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hc)
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (fun e => by rw [e] at hd; omega)
  have shift : ∃ r : ℕ, 0 < r ∧ r ≤ max 13 ((n+9).sqrt - 8) ∧ r % 2 = 1 ∧ p ∣ r + 8 := by
    by_cases h : 9 ≤ p
    · exact ⟨p - 8, by omega, by omega, by omega, by rw [show p - 8 + 8 = p by omega]⟩
    have := hp.two_le
    rcases (show p = 3 ∨ p = 5 ∨ p = 7 by omega) with h3 | h5 | h7
    · exact ⟨1, by decide, by omega, by decide, by rw [h3]; decide⟩
    · exact ⟨7, by decide, by omega, by decide, by rw [h5]; decide⟩
    · exact ⟨13, by decide, by omega, by decide, by rw [h7]; decide⟩
  obtain ⟨r, hr, hrb, hro, hrd⟩ := shift
  have hsq : (n+9).sqrt < n := Nat.sqrt_lt'.mpr (by nlinarith)
  let t := n - r
  have ht : 2 ≤ t := by omega
  have htn : t < n := by omega
  by_contra hnone
  have hone (k : ℕ) (hk : t ≤ k) (hkn : k < n) : d k = 1 := by
    by_contra h
    exact hnone ⟨k, by omega, by omega, hkn, h⟩
  have hline (k : ℕ) (hk : t ≤ k) (hkn : k ≤ n) :
      a (k-1) + t = a (t-1) + k := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have h := (at_n (n := k) (by omega)).1
      rw [hone k hk (by omega)] at h
      have := ih (by omega)
      rw [Nat.add_sub_cancel]
      omega
  have ha : a (t-1) = t + 1 + (n+9) := by
    have := hline n htn.le le_rfl
    omega
  have htdiv : p ∣ t + 1 := by
    rw [show t + 1 = n + 9 - (r + 8) by omega]
    exact Nat.dvd_sub hd hrd
  have hg : p ∣ d t := by
    rw [(at_n ht).2, if_neg (by omega : ¬ t % 2 = 0), ha]
    exact Nat.dvd_gcd htdiv (Nat.dvd_add htdiv hd)
  rw [hone t le_rfl htn] at hg
  exact hp.not_dvd_one hg


/-- The shifted value a(k-1)-k never decreases. -/
lemma rise {i j : ℕ} (hi : 2 ≤ i) (ij : i ≤ j) :
    a (i-1) + j ≤ a (j-1) + i := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have step := (at_n (hi.trans hj)).1
    have pos := dpos (hi.trans hj)
    rw [Nat.add_sub_cancel]
    omega

/-- A return to the line after an off-line jump cannot occur too soon. -/
lemma return_bound {n s : ℕ} (hn : 2 ≤ n) (off : a (n-1) ≠ 2*n+10)
    (ns : n ≤ s) (hit : a (s-1) = 2*s+10) : 4*d n ≤ s+10 := by
  have lt : n < s := by
    rcases ns.eq_or_lt with e | e
    · exact (off (e.symm ▸ hit)).elim
    · exact e
  have r := rise (i := n+1) (by omega) lt
  rw [Nat.add_sub_cancel] at r
  have := far_jump hn off
  omega

/-- A short interval between hits cannot contain an off-line record. -/
theorem between_hits {r n s : ℕ} (hr : 2 ≤ r) (rn : r < n) (ns : n < s)
    (left : a (r-1) = 2*r+10) (right : a (s-1) = 2*s+10)
    (size : s+5 ≤ 4*(r+5)+2) (record : IsRecord n) :
    a (n-1) = 2*n+10 := by
  by_contra off
  have upper := return_bound (n := n) (by omega) off ns.le right
  have low := record.2 r hr rn
  have val := (Benstock.fundamental_record hr left).2
  have pr := (lower hr).2
  have pn := (lower (n := n) (by omega)).2
  have hodd : d n % 2 = 1 := by
    have step := (at_n (n := n) (by omega)).1
    have next := (lower (n := n+1) (by omega)).2
    rw [Nat.add_sub_cancel] at next
    omega
  omega

/-- Select the last nonunit jump, retaining the original distance bound. -/
lemma latest {n w : ℕ}
    (exists_jump : ∃ u : ℕ, 2 ≤ u ∧ n ≤ u+w ∧ u < n ∧ d u ≠ 1) :
    ∃ t : ℕ, 2 ≤ t ∧ n ≤ t+w ∧ t < n ∧ d t ≠ 1 ∧
      ∀ k, t < k → k < n → d k = 1 := by
  let S := (Finset.range n).filter fun k => 2 ≤ k ∧ n ≤ k+w ∧ d k ≠ 1
  obtain ⟨u, hu, hw, un, hd⟩ := exists_jump
  have ne : S.Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr un, hu, hw, hd⟩⟩
  obtain ⟨lt,lo,near,non⟩ := Finset.mem_filter.mp (S.max'_mem ne)
  refine ⟨S.max' ne, lo, near, Finset.mem_range.mp lt, non, ?_⟩
  intro k hk kn
  by_contra h
  exact hk.not_ge (S.le_max' k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr kn, by omega, by omega, h⟩))

lemma unit_run {t n : ℕ} (ht : 2 ≤ t) (tn : t < n)
    (ones : ∀ k, t < k → k < n → d k = 1) :
    a (n-1) + t + 1 = a t + n := by
  induction n, tn using Nat.le_induction with
  | base => rw [show t.succ - 1 = t by omega]; omega
  | succ n hn ih =>
    have := ih (fun k hk kn => ones k hk (by omega))
    have step := (at_n (n := n) (by omega)).1
    rw [ones n hn (by omega)] at step
    rw [Nat.add_sub_cancel]
    omega

lemma previous_dvd {t n : ℕ} (ht : 2 ≤ t) (tn : t < n)
    (ones : ∀ k, t < k → k < n → d k = 1) :
    d t ∣ a (n-1) + 1 - (if t % 2 = 0 then n+5 else n+1) := by
  have h := unit_run ht tn ones
  have v := at_n ht
  have left : d t ∣ (if t % 2 = 0 then t+5 else t+1) := by
    rw [v.2]; exact Nat.gcd_dvd_left _ _
  have right : d t ∣ a (t-1) := by rw [v.2]; exact Nat.gcd_dvd_right _ _
  have full : d t ∣ a t := by rw [v.1]; exact Nat.dvd_add right (dvd_refl _)
  rw [show a (n-1) + 1 - (if t % 2 = 0 then n+5 else n+1) =
      a t - (if t % 2 = 0 then t+5 else t+1) by split <;> omega]
  exact Nat.dvd_sub full left

lemma affine_gcd {k n : ℕ} (hk : 2 ≤ k) (eq : a (k-1) = k+n+10) :
    d k = (if k % 2 = 0 then Nat.gcd (k+5) (n+5) else Nat.gcd (k+1) (n+9)) := by
  rw [(at_n hk).2, eq]
  split
  · rw [show k+n+10 = n+5+(k+5) by omega, Nat.gcd_add_self_right]
  · rw [show k+n+10 = n+9+(k+1) by omega, Nat.gcd_add_self_right]

/-- Predict a return from a single value a(t). The intermediate tests
depend only on the two fixed integers n+5 and n+9. -/
lemma return_iff {t n : ℕ} (ht : 2 ≤ t) (tn : t < n) (eq : a t = t+n+11) :
    a (n-1) = 2*n+10 ↔
      ∀ k, t < k → k < n →
        (if k % 2 = 0 then Nat.gcd (k+5) (n+5) else Nat.gcd (k+1) (n+9)) = 1 := by
  constructor
  · intro hit k tk kn
    have l := rise (i := t+1) (j := k) (by omega) tk
    rw [Nat.add_sub_cancel] at l
    have l' := rise (i := k+1) (j := n) (by omega) kn
    rw [Nat.add_sub_cancel] at l'
    have hs := (at_n (n := k) (by omega)).1
    have hp := dpos (n := k) (by omega)
    rw [← affine_gcd (k := k) (n := n) (by omega) (by omega)]
    omega
  · intro tests
    have line (k : ℕ) (tk : t < k) (kn : k ≤ n) : a (k-1) = k+n+10 := by
      induction k, tk using Nat.le_induction with
      | base => rw [show t.succ - 1 = t by omega]; omega
      | succ k tk ih =>
        have he := ih (by omega)
        have step := (at_n (n := k) (by omega)).1
        rw [affine_gcd (k := k) (by omega) he, tests k tk (by omega)] at step
        rw [Nat.add_sub_cancel]
        omega
    have := line n tn le_rfl
    omega

/-- Indices 9 through 14 do not improve the record at 8. -/
lemma rec_large {n : ℕ} (hn : 9 ≤ n) (hr : IsRecord n) : 15 ≤ n := by
  by_contra! h
  have h8 := hr.2 8 (by decide) (by omega)
  have bad : ¬ d 8 < d n := by interval_cases n <;> decide +kernel
  exact bad h8


/-- A uniform bound on consecutive returns would suffice for the
off-line companion condition, without any primality hypothesis. -/
theorem short_returns (h : ∀ r : ℕ, 2 ≤ r → a (r-1) = 2*r+10 →
    ∃ s : ℕ, r < s ∧ a (s-1) = 2*s+10 ∧ s+5 ≤ 4*(r+5)+2) : H3 := by
  intro n hn recd _ delay
  let S := (Finset.range n).filter fun r => 2 ≤ r ∧ a (r-1) = 2*r+10
  have ne : S.Nonempty := ⟨2, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), le_rfl, by decide +kernel⟩⟩
  let r := S.max' ne
  have mr : r ∈ S := S.max'_mem ne
  obtain ⟨hr, lo, hit⟩ := Finset.mem_filter.mp mr
  have rn : r < n := Finset.mem_range.mp hr
  obtain ⟨s,rs,ret,small⟩ := h r lo hit
  have ns : n ≤ s := by
    by_contra! early
    exact rs.not_ge (S.le_max' s (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr early, by omega, ret⟩))
  have val : a (n-1) = 2*n+10 := by
    rcases ns.eq_or_lt with he | he
    · rw [he]; exact ret
    exact between_hits lo rn he hit ret small recd
  have eq := (Benstock.fundamental_record recd.1 val).2
  have := delay n le_rfl val
  omega

/-- The three conditions do not strengthen the assigned statement. -/
theorem converse (h : OMA.R_oeis_a213536_R1.H1) : H1 ∧ H2 ∧ H3 := by
  have all (n : ℕ) (hn : 9 ≤ n) (recn : IsRecord n) :
      (d n).Prime ∧ (d n + 4).Prime := by
    by_cases hit : a (n-1) = 2*n+10
    · by_cases width : n < 2+2*(n+9).sqrt
      · exact h n hn recn (Or.inr (Or.inl width))
      by_cases near : ∃ t : ℕ, n ≤ t+2*(n+9).sqrt ∧ t<n ∧ d t ≠ 1
      · exact h n hn recn (Or.inr (Or.inr near))
      exact Benstock.clean_fundamental recn.1 hit (by omega)
        (fun t lo hi => by by_contra bad; exact near ⟨t, lo, hi, bad⟩)
    exact h n hn recn (Or.inl hit)
  refine ⟨?_,?_,?_⟩
  · intro n _ hn recn _ _ _ _ _ _
    exact (all n hn recn).1
  · intro t n ht _ hn tn eq _ tests
    have hit := (return_iff ht tn eq).mpr tests
    obtain ⟨recn,jump⟩ := Benstock.fundamental_record (by omega : 2 ≤ n) hit
    have prime := (all n (by omega) recn).2
    rw [jump] at prime
    exact prime
  · intro n hn recn _ _
    exact (all n hn recn).2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a213536_R1.H1 := by
  intro h1 h2 h3 n hn recn _
  constructor
  · by_contra bad
    have hd : 1 < d n := lt_of_le_of_lt (dpos (n := 2) le_rfl)
      (recn.2 2 le_rfl (by omega))
    obtain ⟨t,ht,near,tn,non,ones⟩ := latest (composite_jump hn hd bad)
    exact bad (h1 n t hn recn ht tn non near ones (previous_dvd ht tn ones))
  · by_cases hit : a (n-1) = 2*n+10
    · have large := rec_large hn recn
      rw [(Benstock.fundamental_record recn.1 hit).2]
      change (n+9).Prime
      by_contra bad
      obtain ⟨t,ht,near,tn,non,ones⟩ := latest (companion large hit bad)
      have eq : a t = t+n+11 := by
        have := unit_run ht tn ones
        omega
      exact bad (h2 t n ht non large tn eq near ((return_iff ht tn eq).mp hit))
    exact h3 n hn recn (far_jump recn.1 hit) (fun _ => return_bound recn.1 hit)

end OMA.R_oeis_a213536_R1_H1_R1
