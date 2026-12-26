import OMAReductions.R_oeis_a066426_R2_H1_R1_H3_R1

-- Reduction oeis-a066426.R2.H1.R1.H3.R1.H2.R1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A066426
-- Related equation: https://oeis.org/A050474
-- This is the plus-one case of the smaller even endpoint analysis of @rongou.
-- Both remaining tests are on a proper prefix of the prime factorization.
-- For each prefix only the divisors a with a^2 < N have to be considered.
-- The shifted prime excludes 7 and forces 11 not to divide the totient.
-- The Euler product then gives the explicit size and support bounds.
-- The two comparison ideas below are adapted from the following sources
-- via our exchange argument for A318988 (PR 373029).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/oeis-a376337.R1.H2.R1.H1.R1.H3.R1.lean#L43-L145 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/oeis-a219930.R2.lean#L400-L408 (via LTS Wiki)

namespace OMA.R_oeis_a066426_R2_H1_R1_H3_R1_H2_R1

open Finset

/-- Prefixes divisible by five. The test uses only m and a small divisor of N. -/
def H1 : Prop :=
  ∀ m : ℕ, Squarefree m → 5 ∣ m → 23 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors, 5 ≤ p ∧ p ≠ 7 ∧ ¬ 11 ∣ p-1 ∧ ¬ 5 ∣ p-1) →
    let V := 2 * m.totient
    let D := V-m
    let N := m*V+D
    0 < D → ∀ a : ℕ, 0 < a → a*a < N → a ∣ N →
      D ∣ a+V → D ∣ N/a+V →
      let r := (a+V)/D
      let s := (N/a+V)/D
      (∀ p ∈ m.primeFactors, p < r) → r.Prime → s.Prime → r < s →
        1381861771003518065853042351506020194400988965 ≤ m*r*s →
        ¬ ((m*r*s-21)/2).Prime


/-- Prefixes not divisible by five. The test uses only m and a small divisor of N. -/
def H2 : Prop :=
  ∀ m : ℕ, Squarefree m → ¬ 5 ∣ m → 33 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors, 5 ≤ p ∧ p ≠ 7 ∧ ¬ 11 ∣ p-1) →
    let V := 2 * m.totient
    let D := V-m
    let N := m*V+D
    0 < D → ∀ a : ℕ, 0 < a → a*a < N → a ∣ N →
      D ∣ a+V → D ∣ N/a+V →
      let r := (a+V)/D
      let s := (N/a+V)/D
      (∀ p ∈ m.primeFactors, p < r) → r.Prime → s.Prime → r < s →
        187399463454781010945003299424216339138820432361340434940917979701 ≤ m*r*s →
        ¬ ((m*r*s-21)/2).Prime


-- The two product comparisons below use a common exchange argument.
-- For each element, match it to itself if possible and to an unused
-- element of the other set otherwise.
lemma exchange (f g : ℕ → ℕ) (A B : Finset ℕ) (hc : A.card ≤ B.card)
    (hle : ∀ b ∈ B, g b ≤ f b)
    (hab : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → f a * g b ≤ g a * f b) :
    (∏ a ∈ A, f a) * (∏ b ∈ B, g b) ≤ (∏ a ∈ A, g a) * (∏ b ∈ B, f b) := by
  induction A using Finset.induction_on generalizing B with
  | empty =>
    simp only [prod_empty, one_mul]
    exact Finset.prod_le_prod' hle
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha] at hc
    obtain ⟨b, hb, hbA, haB, hp⟩ :
        ∃ b ∈ B, b ∉ A ∧ a ∉ B.erase b ∧ f a * g b ≤ g a * f b := by
      by_cases h : a ∈ B
      · exact ⟨a, h, ha, notMem_erase _ _, (mul_comm _ _).le⟩
      obtain ⟨b, hb, hba⟩ := Finset.not_subset.mp
        (show ¬ B ⊆ A from fun hh => (by have := card_le_card hh; omega))
      exact ⟨b, hb, hba, fun e => h (mem_of_mem_erase e),
        hab a (mem_insert_self _ _) h b hb (by simp [hba, show b ≠ a by rintro rfl; contradiction])⟩
    have e := ih (B.erase b) (by rw [card_erase_of_mem hb]; omega)
      (fun i hi => hle i (mem_of_mem_erase hi)) (by
        intro i hi hin j hj hjn
        apply hab i (mem_insert_of_mem hi) _ j (mem_of_mem_erase hj)
        · exact fun h => (mem_insert.mp h).elim (fun u => haB (u ▸ hj)) hjn
        · exact fun h => hin (mem_erase.mpr ⟨by rintro rfl; exact hbA hi, h⟩))
    rw [prod_insert ha, prod_insert ha, ← mul_prod_erase B g hb, ← mul_prod_erase B f hb]
    have hmul := Nat.mul_le_mul hp e
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul

-- Compare all prime factors to an initial list S of admissible primes.
-- The cutoff b is the next admissible prime after S.
lemma support {o b : ℕ} (ho : 1000 < o) (he : 2 * o.totient = o + 1)
    (S : Finset ℕ) (hs : ∀ p ∈ S, 0 < p ∧ p < b)
    (hb : ∀ p ∈ o.primeFactors, p ∉ S → b ≤ p)
    (hr : 1001 * (∏ p ∈ S, p) ≤ 2000 * ∏ p ∈ S, (p-1)) :
    S.card < o.primeFactors.card ∧ b * (∏ p ∈ S, p) ≤ o := by
  have hc : S.card < o.primeFactors.card := by
    by_contra! h
    have cp := exchange (fun p => p) (fun p => p-1) o.primeFactors S h
      (fun p _ => Nat.sub_le _ _) (by
        intro p hp hn q hq _
        have hp' := hb p hp hn
        obtain ⟨hl,hu⟩ := hs q hq
        have eq : p * (q-1) + p = (p-1) * q + q := by
          rw [← Nat.mul_succ, ← Nat.succ_mul, show (q-1).succ = q by omega,
            show (p-1).succ = p by omega]
        omega)
    have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hs p hp).1
    have a : 1001 * (∏ p ∈ o.primeFactors, p) ≤ 2000 * ∏ p ∈ o.primeFactors, (p-1) := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc
        _ = (∏ p ∈ o.primeFactors, p) * (1001 * ∏ p ∈ S, p) := by ac_rfl
        _ ≤ (∏ p ∈ o.primeFactors, p) * (2000 * ∏ p ∈ S, (p-1)) := Nat.mul_le_mul_left _ hr
        _ = 2000 * ((∏ p ∈ o.primeFactors, p) * ∏ p ∈ S, (p-1)) := by ac_rfl
        _ ≤ 2000 * ((∏ p ∈ o.primeFactors, (p-1)) * ∏ p ∈ S, p) := Nat.mul_le_mul_left _ cp
        _ = _ := by ac_rfl
    have z := Nat.mul_le_mul_left (o / ∏ p ∈ o.primeFactors, p) a
    rw [mul_left_comm _ 1001, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd o),
      mul_left_comm _ 2000, ← Nat.totient_eq_div_primeFactors_mul] at z
    omega
  have hn : b ∉ S := fun h => (Nat.lt_irrefl b) (hs b h).2
  have cmp := exchange (fun p => p) (fun _ => 1) (insert b S) o.primeFactors
    (by rw [card_insert_of_notMem hn]; exact hc)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) (by
      intro p hp _ q hq hqn
      have hq' := hb q hq (fun h => hqn (mem_insert_of_mem h))
      rw [mul_one, one_mul]
      rcases mem_insert.mp hp with rfl | hp
      · exact hq'
      · exact (hs p hp).2.le.trans hq')
  simp only [prod_const_one, mul_one, one_mul, prod_insert hn] at cmp
  exact ⟨hc, cmp.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd o))⟩

lemma avoid_eleven {o : ℕ} (h : 300 < o) (hp : ((o-21)/2).Prime)
    (he : 2 * o.totient = o+1) : ¬ 11 ∣ o.totient := by
  intro hd
  have hq : 11 ∣ (o-21)/2 := by omega
  rcases (Nat.dvd_prime hp).mp hq with hq | hq <;> omega

lemma avoid_seven {o : ℕ} (h : 300 < o) (hp : ((o-21)/2).Prime)
    (he : 2 * o.totient = o+1) : ¬ 7 ∣ o := by
  intro hd
  have hq : 7 ∣ (o-21)/2 := by omega
  rcases (Nat.dvd_prime hp).mp hq with hq | hq <;> omega

lemma admissible {o : ℕ} (ho : 300 < o) (h3 : ¬ 3 ∣ o) (hp : ((o-21)/2).Prime)
    (he : 2 * o.totient = o+1) {p : ℕ} (h : p ∈ o.primeFactors) :
    5 ≤ p ∧ p ≠ 7 ∧ ¬ 11 ∣ p-1 ∧ (5 ∣ o → ¬ 5 ∣ p-1) := by
  have hr := Nat.prime_of_mem_primeFactors h
  have hd := Nat.dvd_of_mem_primeFactors h
  have ht := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime hr] at ht
  have h7 := avoid_seven ho hp he
  have h11 := avoid_eleven ho hp he
  refine ⟨?_, ?_, fun h => h11 (h.trans ht), ?_⟩
  · have h2 := hr.two_le
    have a : p ≠ 2 := by intro e; rw [e] at hd; omega
    have b : p ≠ 3 := by intro e; rw [e] at hd; contradiction
    have c : p ≠ 4 := by intro e; rw [e] at hr; exact (by decide : ¬ Nat.Prime 4) hr
    omega
  · intro e; rw [e] at hd; contradiction
  · intro _ h5
    have := h5.trans ht
    omega

lemma enough {o : ℕ} (ho : 300 < o) (h3 : ¬ 3 ∣ o) (hp : ((o-21)/2).Prime)
    (he : 2 * o.totient = o+1) (hc : 7 ≤ o.primeFactors.card) : 1000 < o := by
  have hlow : 5 ^ 7 ≤ o := calc
    5 ^ 7 ≤ 5 ^ o.primeFactors.card := Nat.pow_le_pow_right (by decide) hc
    _ ≤ ∏ p ∈ o.primeFactors, p :=
      Finset.pow_card_le_prod o.primeFactors (fun p : ℕ => p) 5
        (fun _ h => (admissible ho h3 hp he h).1)
    _ ≤ o := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd o)
  exact lt_of_lt_of_le (by decide : 1000 < (5:ℕ)^7) hlow

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma with_five {o : ℕ} (ho : 300 < o) (h3 : ¬ 3 ∣ o) (hp : ((o-21)/2).Prime)
    (he : 2 * o.totient = o+1) (hc : 7 ≤ o.primeFactors.card) (h5 : 5 ∣ o) :
    25 ≤ o.primeFactors.card ∧ 1381861771003518065853042351506020194400988965 ≤ o := by
  let S : Finset ℕ := {5,13,17,19,29,37,43,47,53,59,73,79,83,97,103,107,109,113,127,137,139,149,157,163}
  have hs : ∀ p ∈ S, 0 < p ∧ p < 167 := by
    intro p h
    simp [S] at h
    omega
  have hb : ∀ p ∈ o.primeFactors, p ∉ S → 167 ≤ p := by
    intro p h hn
    by_contra! hlt
    obtain ⟨hl, h7, h11, haux⟩ := admissible ho h3 hp he h
    have e : ∀ z : Fin 167, 5 ≤ z.val → z.val.Prime → z.val ≠ 7 →
        (¬ 11 ∣ z.val-1) → (¬ 5 ∣ z.val-1) → z.val ∈ S := by decide
    exact hn (e ⟨p,hlt⟩ hl (Nat.prime_of_mem_primeFactors h) h7 h11
      (haux h5))
  have hr : 1001 * (∏ p ∈ S, p) ≤ 2000 * ∏ p ∈ S, (p-1) := by decide
  obtain ⟨hc', hm⟩ := support (enough ho h3 hp he hc) he S hs hb hr
  rw [show S.card = 24 by decide] at hc'
  exact ⟨hc', le_trans (by decide : 1381861771003518065853042351506020194400988965 ≤ 167 * ∏ p ∈ S, p) hm⟩


set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma without_five {o : ℕ} (ho : 300 < o) (h3 : ¬ 3 ∣ o) (hp : ((o-21)/2).Prime)
    (he : 2 * o.totient = o+1) (hc : 7 ≤ o.primeFactors.card) (h5 : ¬ 5 ∣ o) :
    35 ≤ o.primeFactors.card ∧ 187399463454781010945003299424216339138820432361340434940917979701 ≤ o := by
  let S : Finset ℕ := {11,13,17,19,29,31,37,41,43,47,53,59,61,71,73,79,83,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179}
  have hs : ∀ p ∈ S, 0 < p ∧ p < 181 := by
    intro p h
    simp [S] at h
    omega
  have hb : ∀ p ∈ o.primeFactors, p ∉ S → 181 ≤ p := by
    intro p h hn
    by_contra! hlt
    obtain ⟨hl, h7, h11, haux⟩ := admissible ho h3 hp he h
    have e : ∀ z : Fin 181, 5 ≤ z.val → z.val.Prime → z.val ≠ 7 →
        (¬ 11 ∣ z.val-1) → (z.val ≠ 5) → z.val ∈ S := by decide
    exact hn (e ⟨p,hlt⟩ hl (Nat.prime_of_mem_primeFactors h) h7 h11
      (by intro a; change p = 5 at a; have := Nat.dvd_of_mem_primeFactors h; rw [a] at this; contradiction))
  have hr : 1001 * (∏ p ∈ S, p) ≤ 2000 * ∏ p ∈ S, (p-1) := by decide
  obtain ⟨hc', hm⟩ := support (enough ho h3 hp he hc) he S hs hb hr
  rw [show S.card = 34 by decide] at hc'
  exact ⟨hc', le_trans (by decide : 187399463454781010945003299424216339138820432361340434940917979701 ≤ 181 * ∏ p ∈ S, p) hm⟩

lemma peel {n p : ℕ} (sq : Squarefree n) (hp : p ∈ n.primeFactors) :
    ∃ m : ℕ, n = m*p ∧ Squarefree m ∧ m.primeFactors = n.primeFactors.erase p ∧
      n.totient = m.totient * (p-1) := by
  have pr := Nat.prime_of_mem_primeFactors hp
  obtain ⟨m,rfl⟩ := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨c,_,sm⟩ := Nat.squarefree_mul_iff.mp sq
  have hn : p ∉ m.primeFactors := fun h =>
    (pr.coprime_iff_not_dvd.mp c) (Nat.dvd_of_mem_primeFactors h)
  refine ⟨m, mul_comm _ _, sm, ?_, ?_⟩
  · rw [c.primeFactors_mul, pr.primeFactors, Finset.singleton_union, Finset.erase_insert hn]
  · rw [Nat.totient_mul c, Nat.totient_prime pr, mul_comm]

lemma last_two {o : ℕ} (sq : Squarefree o) (hc : 7 ≤ o.primeFactors.card) :
    ∃ m r s : ℕ, o = m*r*s ∧ Squarefree m ∧ r.Prime ∧ s.Prime ∧ r < s ∧
      m.primeFactors.card + 2 = o.primeFactors.card ∧
      (∀ p ∈ m.primeFactors, p < r) ∧
      o.totient = m.totient * (r-1) * (s-1) := by
  have hne : o.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let s := o.primeFactors.max' hne
  have hs : s ∈ o.primeFactors := Finset.max'_mem _ hne
  obtain ⟨k, ok', sk, ek, tk⟩ := peel sq hs
  have ck : k.primeFactors.card + 1 = o.primeFactors.card := by
    rw [ek, card_erase_of_mem hs]; omega
  have hnk : k.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let r := k.primeFactors.max' hnk
  have hr : r ∈ k.primeFactors := Finset.max'_mem _ hnk
  obtain ⟨m, km, sm, em, tm⟩ := peel sk hr
  have rs : r < s := by
    have hr' := hr
    rw [ek] at hr'
    exact Finset.lt_max'_of_mem_erase_max' _ hne hr'
  refine ⟨m,r,s,by rw [ok',km],sm,Nat.prime_of_mem_primeFactors hr,
    Nat.prime_of_mem_primeFactors hs,rs,?_,?_,by rw [tk,tm]⟩
  · rw [em, card_erase_of_mem hr]; omega
  · intro p h
    rw [em] at h
    exact Finset.lt_max'_of_mem_erase_max' _ hnk h

-- The two last prime factors can be recovered from a divisor below the
-- square root of a single number depending only on the prefix m.
lemma complete_pair (m V r s : ℕ) (hr : 1 < r) (hrs : r < s)
    (he : V * (r-1) * (s-1) = m*r*s + 1) :
    let D := V-m
    let N := m*V+D
    0 < D ∧ ∃ a : ℕ, 0 < a ∧ a*a < N ∧ a ∣ N ∧
      D*r = a+V ∧ D*s = N/a+V := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  rw [Nat.succ_sub_one, Nat.succ_sub_one] at he
  intro D N
  have hd : 0 < D := by
    have h : m < V := by
      by_contra! h
      have hh := Nat.mul_le_mul (Nat.mul_le_mul h (Nat.le_succ u)) (Nat.le_succ v)
      omega
    unfold D
    omega
  have vd : V = m+D := by unfold D; omega
  have e : D*u*v = m*(u+v+1)+1 := by
    suffices m*u*v + D*u*v = m*u*v + (m*(u+v+1)+1) from Nat.add_left_cancel this
    calc
      _ = (m+D)*u*v := by ring
      _ = m*u.succ*v.succ+1 := by rw [← vd]; exact he
      _ = _ := by simp only [Nat.succ_eq_add_one]; ring
  have hmu : m < D*u := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right v h
    have h2 := Nat.mul_le_mul_left m (show v ≤ u+v+1 by omega)
    omega
  have huv := Nat.mul_lt_mul_of_pos_left (show u < v by omega) hd
  let a := D*u-m
  let b := D*v-m
  have ha : 0 < a := by unfold a; omega
  have hab : a < b := by unfold a b; omega
  have hu : D*u = a+m := by unfold a; omega
  have hv : D*v = b+m := by unfold b; omega
  have hprod : a*b = N := by
    suffices a*b + m*(D*u+D*v) = N + m*(D*u+D*v) from Nat.add_right_cancel this
    calc
      _ = (a+m)*(b+m)+m*m := by rw [hu,hv]; ring
      _ = D*(D*u*v)+m*m := by rw [←hu,←hv]; ring
      _ = _ := by rw [e]; unfold N; rw [vd]; ring
  have hdiv : N/a = b := by
    rw [← hprod]
    exact Nat.mul_div_cancel_left _ ha
  refine ⟨hd, a, ha, ?_, ⟨b,hprod.symm⟩, ?_, ?_⟩
  · rw [← hprod]
    exact Nat.mul_lt_mul_of_pos_left hab ha
  · rw [Nat.mul_succ, hu, vd, Nat.add_assoc]
  · rw [hdiv, Nat.mul_succ, hv, vd, Nat.add_assoc]

theorem main : H1 → H2 → OMA.R_oeis_a066426_R2_H1_R1_H3_R1.H2 := by
  intro h₁ h₂ o ho sq _ h3 hc _ hp he
  obtain ⟨m,r,s,eo,sm,pr,ps,rs,cc,lt,ph⟩ := last_two sq hc
  have sub : ∀ p ∈ m.primeFactors, p ∈ o.primeFactors := by
    intro p h
    have hm : m ∣ o := by rw [eo]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,
      (Nat.dvd_of_mem_primeFactors h).trans hm, by omega⟩
  have hr : 5 < r := by
    obtain ⟨p,hp'⟩ := Finset.card_pos.mp (show 0 < m.primeFactors.card by omega)
    exact lt_of_le_of_lt (admissible ho h3 hp he (sub p hp')).1 (lt p hp')
  have hf : 5 ∣ o ↔ 5 ∣ m := by
    rw [eo]
    have pf : Nat.Prime 5 := by decide
    rw [pf.dvd_mul, pf.dvd_mul]
    have hn : ¬ 5 ∣ r := by
      intro h; rcases (Nat.dvd_prime pr).mp h with h | h <;> omega
    have hn' : ¬ 5 ∣ s := by
      intro h; rcases (Nat.dvd_prime ps).mp h with h | h <;> omega
    simp [hn,hn']
  let V := 2*m.totient
  let D := V-m
  let N := m*V+D
  have e : V * (r-1) * (s-1) = m*r*s + 1 := by
    unfold V
    rw [mul_assoc 2, mul_assoc 2, ← ph, he, eo]
  obtain ⟨hd,a,ha,hs,had,er,es⟩ := complete_pair m V r s pr.one_lt rs e
  have dr : D ∣ a+V := ⟨r,er.symm⟩
  have ds : D ∣ N/a+V := ⟨s,es.symm⟩
  have xr : (a+V)/D = r := by rw [← er]; exact Nat.mul_div_cancel_left _ hd
  have xs : (N/a+V)/D = s := by rw [← es]; exact Nat.mul_div_cancel_left _ hd
  by_cases hv : 5 ∣ o
  · obtain ⟨hk,hn⟩ := with_five ho h3 hp he hc hv
    have good : ∀ p ∈ m.primeFactors, 5 ≤ p ∧ p ≠ 7 ∧ ¬ 11 ∣ p-1 ∧ ¬ 5 ∣ p-1 := by
      intro p h
      obtain ⟨u,v,w,z⟩ := admissible ho h3 hp he (sub p h)
      exact ⟨u,v,w,z hv⟩
    have hh := h₁ m sm (hf.mp hv) (by omega) good hd a ha hs had dr ds
    change (∀ p ∈ m.primeFactors, p < (a+V)/D) → Nat.Prime ((a+V)/D) →
      Nat.Prime ((N/a+V)/D) → (a+V)/D < (N/a+V)/D →
      1381861771003518065853042351506020194400988965 ≤ m*((a+V)/D)*((N/a+V)/D) →
      ¬ ((m*((a+V)/D)*((N/a+V)/D)-21)/2).Prime at hh
    rw [xr,xs,← eo] at hh
    exact hh lt pr ps rs hn hp
  · obtain ⟨hk,hn⟩ := without_five ho h3 hp he hc hv
    have good : ∀ p ∈ m.primeFactors, 5 ≤ p ∧ p ≠ 7 ∧ ¬ 11 ∣ p-1 := by
      intro p h
      obtain ⟨u,v,w,_⟩ := admissible ho h3 hp he (sub p h)
      exact ⟨u,v,w⟩
    have hh := h₂ m sm (mt hf.mpr hv) (by omega) good hd a ha hs had dr ds
    change (∀ p ∈ m.primeFactors, p < (a+V)/D) → Nat.Prime ((a+V)/D) →
      Nat.Prime ((N/a+V)/D) → (a+V)/D < (N/a+V)/D →
      187399463454781010945003299424216339138820432361340434940917979701 ≤ m*((a+V)/D)*((N/a+V)/D) →
      ¬ ((m*((a+V)/D)*((N/a+V)/D)-21)/2).Prime at hh
    rw [xr,xs,← eo] at hh
    exact hh lt pr ps rs hn hp

end OMA.R_oeis_a066426_R2_H1_R1_H3_R1_H2_R1
