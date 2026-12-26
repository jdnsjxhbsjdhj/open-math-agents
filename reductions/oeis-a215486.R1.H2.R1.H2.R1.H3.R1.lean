import OMAReductions.R_oeis_a215486_R1_H2_R1_H2_R1

-- Reduction oeis-a215486.R1.H2.R1.H2.R1.H3.R1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A215486
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373694
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373636
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373494
-- Related work on Lehmer completions: https://github.com/anaxia-research/eLhmr
-- Remove the two greatest primes r < s and retain their prefix P.
-- For T = phi(P), the missing quotient is forced to be floor(P/T) + 1.
-- Thus V = k*T and D = V-P are explicit and 0 < D < T. The positive
-- factors A = D*r-V, B = D*s-V of P*V-D determine the two primes.
-- The first test only has a single pair per prefix. In the other test
-- A runs over bounded divisors in a fixed progression.

namespace OMA.R_oeis_a215486_R1_H2_R1_H2_R1_H3_R1

open Finset

/-- The factor 3 forces a large prefix ratio, k = 1 mod 3 and a fixed class of s. -/
def H1 : Prop :=
  ∀ P : ℕ, Squarefree P → 12 ≤ P.primeFactors.card → ¬ 2 ∣ P → ¬ 3 ∣ P →
    let T := P.totient
    let k := P/T+1
    let V := k*T
    let D := V-P
    let F := P*V-D
    3*T < P → k % 3 = 1 → 0 < D → D < T → P.Coprime V → ¬ 3 ∣ V →
    3 ∣ F → 2*D ∣ 3+P → D ∣ V+F/3 →
    let r := (V+3)/D
    let s := (V+F/3)/D
    (∀ p ∈ P.primeFactors, p < r) → r.Prime → r < s →
    s % 8192 = 5461 → ¬ s.Prime

/-- All larger factors. The two missing primes and the quotient are computed. -/
def H2 : Prop :=
  ∀ P : ℕ, Squarefree P → 12 ≤ P.primeFactors.card → ¬ 2 ∣ P →
    (¬ 3 ∣ P ∨ 39999998 ≤ P.primeFactors.card) →
    let T := P.totient
    let k := P/T+1
    let V := k*T
    let D := V-P
    let F := P*V-D
    0 < D → D < T → P.Coprime V → ∀ A : ℕ, 5 ≤ A →
    (3 ∣ A → k % 3 = 1) → A < P → A ∣ F → A*(A+2*D) ≤ F →
    2*D ∣ A+P → D ∣ V+F/A →
    let r := (V+A)/D
    let s := (V+F/A)/D
    (∀ p ∈ P.primeFactors, p < r) → r.Prime → r < s →
    k*8192 ∣ A*s+1 → ¬ s.Prime

-- Majorize the Euler product by the telescoping product starting at 3.
lemma prefix_ratio {P r : ℕ} (sq : Squarefree P) (ho : ¬ 2 ∣ P) (hr : 3 ≤ r)
    (lt : ∀ p ∈ P.primeFactors, p < r) : 2*P ≤ (r-1)*P.totient := by
  have bound (S : Finset ℕ) :
      ∀ t : ℕ, 3 ≤ t → (∀ p ∈ S, 3 ≤ p) → (∀ p ∈ S, p < t) →
        2 * (∏ p ∈ S, p) ≤ (t-1) * (∏ p ∈ S, (p-1)) := by
    induction S using Finset.induction_on_max with
    | empty =>
      intro t ht _ _
      simp only [prod_empty, mul_one]
      omega
    | insert a S hmax ih =>
      intro t _ hlo hhi
      have ha : a ∉ S := fun h => (Nat.lt_irrefl a) (hmax a h)
      have ha3 := hlo a (mem_insert_self _ _)
      have hat := hhi a (mem_insert_self _ _)
      have h := ih a ha3 (fun p hp => hlo p (mem_insert_of_mem hp)) hmax
      rw [prod_insert ha, prod_insert ha, mul_left_comm 2 a]
      exact (Nat.mul_le_mul_left a h).trans
        (Nat.mul_le_mul_right _ (show a ≤ t-1 by omega))
  have hlo (p : ℕ) (hp : p ∈ P.primeFactors) : 3 ≤ p := by
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : p ≠ 2 := by
      rintro rfl
      exact ho (Nat.dvd_of_mem_primeFactors hp)
    omega
  have h := bound P.primeFactors r hr hlo lt
  rw [Nat.prod_primeFactors_of_squarefree sq] at h
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
    Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul]
  exact h

-- The loss from the final two factors is strictly less than one unit of T.
lemma force_quotient (P T r s k : ℕ) (hr : 1 < r) (hrs : r < s) (hP : 1 < P)
    (hT : 0 < T) (ratio : 2*P ≤ (r-1)*T)
    (eq : (k*T)*(r-1)*(s-1)+1 = P*r*s) :
    P < k*T ∧ k*T < P+T ∧ P/T+1 = k := by
  have expand : P*r*s = P*(r-1)*(s-1) + P*(r+(s-1)) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    rw [Nat.succ_sub_one, Nat.succ_sub_one]
    simp only [Nat.succ_eq_add_one]
    ring
  rw [expand] at eq
  have lo : P < k*T := by
    by_contra hn
    have le := Nat.mul_le_mul_right (s-1)
      (Nat.mul_le_mul_right (r-1) (show k*T ≤ P by omega))
    have lb := Nat.mul_le_mul_left P (show 1 ≤ r+(s-1) by omega)
    rw [Nat.mul_one] at lb
    omega
  have hi : k*T < P+T := by
    have ub : P*(r+(s-1)) ≤ T*(r-1)*(s-1) := by
      calc
        _ ≤ P*((s-1)+(s-1)) := Nat.mul_le_mul_left P (by omega)
        _ = 2*P*(s-1) := by ring
        _ ≤ (r-1)*T*(s-1) := Nat.mul_le_mul_right _ ratio
        _ = _ := by ring
    by_contra hn
    have le := Nat.mul_le_mul_right (s-1)
      (Nat.mul_le_mul_right (r-1) (show P+T ≤ k*T by omega))
    rw [Nat.add_mul, Nat.add_mul] at le
    omega
  have lt : P/T < k := (Nat.div_lt_iff_lt_mul hT).mpr lo
  have ge : k-1 ≤ P/T := (Nat.le_div_iff_mul_le hT).mpr (by
    rw [Nat.sub_mul, Nat.one_mul]
    omega)
  exact ⟨lo, hi, by omega⟩

-- The prime-removal argument is adapted from our reductions above.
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

lemma gap_bound (m q T k : ℕ) (hq : 2 ≤ q) (hm : 1 < m) (hne : q ≠ m)
    (ht : 2 ∣ T) (e : k*T*(q-1)+1 = m*q) :
    let h := k*T-m
    3 ≤ h ∧ h*(q-1) = m-1 ∧ h*q+1 = k*T ∧ ¬ 2 ∣ h := by
  intro h
  have step (x : ℕ) : x*(q-1)+x = x*q := by
    rw [← Nat.mul_succ, show (q-1).succ = q by omega]
  have hmT : m < k*T := by
    by_contra hn
    have hmul := Nat.mul_le_mul_right (q-1) (show k*T ≤ m by omega)
    have := step m
    omega
  have splitT : k*T = m+h := by unfold h; omega
  have hqT : h*q+1 = k*T := by
    have hmul : k*T*q = m*q+h*q := by rw [splitT, Nat.add_mul]
    have := step (k*T)
    omega
  have hg : h*(q-1) = m-1 := by
    have := step h
    omega
  have evenT : 2 ∣ k*T := ht.mul_left k
  have ho : ¬ 2 ∣ h := by
    intro hd
    have : 2 ∣ h*q := hd.mul_right q
    omega
  have hu : h ≠ 1 := by
    intro he
    rw [he, one_mul] at hg
    omega
  exact ⟨by omega, hg, hqT, ho⟩

lemma two_power {m : ℕ} (sq : Squarefree m) (hm : ¬ 2 ∣ m)
    (hc : 13 ≤ m.primeFactors.card) : 8192 ∣ m.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
    Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul]
  have a : (∏ _p ∈ m.primeFactors, (2:ℕ)) ∣ ∏ p ∈ m.primeFactors, (p-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : ¬ 2 ∣ p := fun d => hm (d.trans (Nat.dvd_of_mem_primeFactors hp))
    omega
  rw [Finset.prod_const] at a
  exact (show 2^13 ∣ 2^m.primeFactors.card from pow_dvd_pow 2 hc).trans a

-- Modulo three a product of prime predecessors is either zero or one.
-- See also the related A037225 reduction and
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a066426.R2.H1.R1.lean
lemma residues {m : ℕ} (sq : Squarefree m) (h3 : ¬ 3 ∣ m) :
    m.totient % 3 = 0 ∨ m.totient % 3 = 1 := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
    Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul]
  by_cases h : 3 ∣ ∏ p ∈ m.primeFactors, (p-1)
  · exact Or.inl (by omega)
  right
  have prod (t : Finset ℕ) (sub : t ⊆ m.primeFactors) :
      (∏ p ∈ t, (p-1)) % 3 = 1 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
      have hp' := sub (Finset.mem_insert_self p t)
      have hd : ¬ 3 ∣ p := fun d => h3 (d.trans (Nat.dvd_of_mem_primeFactors hp'))
      have hd' : ¬ 3 ∣ p-1 := fun d => h (d.trans (Finset.dvd_prod_of_mem (fun v : ℕ => v-1) hp'))
      have hpos := (Nat.prime_of_mem_primeFactors hp').pos
      rw [Finset.prod_insert hp, Nat.mul_mod, show (p-1)%3 = 1 by omega,
        ih (fun _ hx => sub (Finset.mem_insert_of_mem hx))]
  exact prod _ (fun _ hp => hp)

lemma remove_one {o q k : ℕ} (sq : Squarefree o) (hc : 14 ≤ o.primeFactors.card)
    (n2 : ¬ 2 ∣ o) (he : k * o.totient + 1 = o) (hq : q ∈ o.primeFactors) :
    ∃ m : ℕ, o=m*q ∧ Squarefree m ∧ m.primeFactors=o.primeFactors.erase q ∧
      13 ≤ m.primeFactors.card ∧ 1 < m ∧ ¬ 2 ∣ m ∧
      o.totient=m.totient*(q-1) ∧
      let h := k*m.totient-m
      3 ≤ h ∧ h*(q-1)=m-1 ∧ h*q+1=k*m.totient ∧ ¬ 2 ∣ h ∧ k*8192 ∣ h*q+1 := by
  obtain ⟨m,eo,sm,em,et⟩ := peel sq hq
  have dm : m ∣ o := by rw [eo]; exact dvd_mul_right _ _
  have m2 : ¬ 2 ∣ m := fun e => n2 (e.trans dm)
  have cc : 13 ≤ m.primeFactors.card := by rw [em,card_erase_of_mem hq]; omega
  have hm : 1 < m := by
    have hm0 := sm.ne_zero
    by_contra! h
    have : m = 1 := by omega
    simp [this] at cc
  have pr := Nat.prime_of_mem_primeFactors hq
  have hne : q ≠ m := by
    intro e
    have hh : q ∈ m.primeFactors := by rw [← e, pr.primeFactors]; simp
    rw [em] at hh
    exact (notMem_erase _ _) hh
  have g : k*m.totient*(q-1)+1=m*q := by rw [mul_assoc, ← et, he, eo]
  have power := two_power sm m2 cc
  obtain ⟨a,b,c,d⟩ := gap_bound m q m.totient k pr.two_le hm hne (by omega) g
  exact ⟨m,eo,sm,em,cc,hm,m2,et,a,b,c,d,by rw [c]; exact mul_dvd_mul_left k power⟩

lemma pair_peel {o : ℕ} (sq : Squarefree o) (hc : 14 ≤ o.primeFactors.card) :
    ∃ P r s : ℕ, o=P*r*s ∧ Squarefree P ∧ 12 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p < r) ∧ r.Prime ∧ s.Prime ∧ r < s ∧
      r ∈ o.primeFactors ∧ s ∈ o.primeFactors ∧ P.primeFactors.card + 2 = o.primeFactors.card ∧
      o.totient=P.totient*(r-1)*(s-1) := by
  have ho : o.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let s := o.primeFactors.max' ho
  have hs : s ∈ o.primeFactors := Finset.max'_mem _ ho
  obtain ⟨m, eo, sm, em, to'⟩ := peel sq hs
  have cm : 13 ≤ m.primeFactors.card := by
    rw [em, card_erase_of_mem hs]
    omega
  have hm : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let r := m.primeFactors.max' hm
  have hr : r ∈ m.primeFactors := Finset.max'_mem _ hm
  obtain ⟨P, ep, sp, ef, tm⟩ := peel sm hr
  have hrs : r ∈ o.primeFactors.erase s := em ▸ hr
  refine ⟨P, r, s, ?_, sp, ?_, ?_, Nat.prime_of_mem_primeFactors hr,
    Nat.prime_of_mem_primeFactors hs, Finset.lt_max'_of_mem_erase_max' _ ho hrs,
    (Finset.mem_erase.mp hrs).2, hs, ?_, ?_⟩
  · rw [eo, ep]
  · rw [ef, card_erase_of_mem hr]
    omega
  · intro p hp
    rw [ef] at hp
    exact Finset.lt_max'_of_mem_erase_max' _ hm hp
  · rw [ef, card_erase_of_mem hr, em, card_erase_of_mem hs]
    omega
  · rw [to', tm]

lemma pair_product (P V D r s A B : ℕ) (eD : V = P+D) (ed : 0 < D)
    (er : 1 < r) (ers : r < s)
    (eq : V*(r-1)*(s-1)+1 = P*r*s) (ea : D*r = V+A) (eb : D*s = V+B) :
    A*B = P*V-D ∧ A < B := by
  have expand : V*(r-1)*(s-1) + V*r + V*s = V*r*s + V := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    rw [Nat.succ_sub_one, Nat.succ_sub_one]
    simp only [Nat.succ_eq_add_one]
    ring
  have bridge : V*r + V*s = D*r*s + V + 1 := by
    suffices P*r*s + (V*r + V*s) = P*r*s + (D*r*s + V + 1) from
      Nat.add_left_cancel this
    calc
      _ = V*(r-1)*(s-1) + V*r + V*s + 1 := by rw [← eq]; ring
      _ = _ := by rw [expand, eD]; ring
  have prod : A*B + D = P*V := by
    suffices A*B + D + V*(D*r+D*s) = P*V + V*(D*r+D*s) from
      Nat.add_right_cancel this
    calc
      _ = (V+A)*(V+B) + V*V + D := by rw [ea, eb]; ring
      _ = D*(D*r*s) + V*V + D := by rw [← ea, ← eb]; ring
      _ = D*(D*r*s + V + 1) + P*V := by rw [eD]; ring
      _ = _ := by rw [← bridge]; ring
  have lt := Nat.mul_lt_mul_of_pos_left ers ed
  rw [ea, eb] at lt
  exact ⟨by rw [← prod, Nat.add_sub_cancel], Nat.lt_of_add_lt_add_left lt⟩

lemma geometry {P V r s A : ℕ} (hr : 1 < r) (hrs : r+2 ≤ s)
    (hro : ¬ 2 ∣ r) (ha : 3 ≤ A) (hm : 1 < P*r)
    (eq : V*(r-1)*(s-1)+1 = P*r*s)
    (e : A*(s-1) = P*r-1) (et : A*s+1 = V*(r-1)) :
    let D := V-P
    let F := P*V-D
    0 < D ∧ A < P ∧ A ∣ F ∧ A*(A+2*D) ≤ F ∧ 2*D ∣ A+P ∧ D ∣ V+F/A ∧
      (V+A)/D = r ∧ (V+F/A)/D = s := by
  intro D F
  have hv : V*(r-1) = P*r+A := by
    have := Nat.mul_succ A (s-1)
    rw [show (s-1).succ = s by omega] at this
    omega
  have hPV : P < V := by
    by_contra hn
    have := Nat.mul_le_mul (show V ≤ P by omega) (show r-1 ≤ r by omega)
    omega
  have hd : 0 < D := by unfold D; omega
  have ev : V = P+D := by unfold D; omega
  have er : D*r = V+A := by
    have step : V*(r-1)+V = V*r := by
      rw [← Nat.mul_succ, show (r-1).succ = r by omega]
    have x : V*r = P*r+D*r := by rw [ev,Nat.add_mul]
    omega
  let B := D*s-V
  have eb : D*s = V+B := by
    have := Nat.mul_le_mul_left D (show r+2 ≤ s from hrs)
    rw [Nat.mul_add, Nat.mul_two] at this
    unfold B
    omega
  obtain ⟨prod,_⟩ := pair_product P V D r s A B ev hd hr (by omega) eq er eb
  change A*B = F at prod
  have hdv : A ∣ F := ⟨B,prod.symm⟩
  have small : A < P := by
    by_contra hn
    have := Nat.mul_le_mul (show P ≤ A by omega) (show r ≤ s-1 by omega)
    omega
  have bound : A+2*D ≤ B := by
    have := Nat.mul_le_mul_left D hrs
    rw [Nat.mul_add, Nat.mul_two] at this
    omega
  have prog : 2*D ∣ A+P := by
    have t : D*(r-1)+D = D*r := by
      rw [← Nat.mul_succ, show (r-1).succ = r by omega]
    rw [show A+P = D*(r-1) by omega, mul_comm 2 D]
    exact mul_dvd_mul_left D (by omega)
  refine ⟨hd,small,hdv,?_,prog,?_,?_,?_⟩
  · rw [← prod]
    exact Nat.mul_le_mul_left _ bound
  · rw [← prod, Nat.mul_div_cancel_left _ (show 0 < A by omega), ← eb]
    exact dvd_mul_right _ _
  · rw [← er, Nat.mul_div_cancel_left _ hd]
  · rw [← prod, Nat.mul_div_cancel_left _ (show 0 < A by omega),
      ← eb, Nat.mul_div_cancel_left _ hd]

lemma exceptional {m s k A : ℕ} (sq : Squarefree m) (hm : 1 < m)
    (e : A*(s-1) = m-1) (et : A*s+1 = k*m.totient)
    (h : 3 ∣ A) : ¬ 3 ∣ m ∧ k % 3 = 1 := by
  have n3 : ¬ 3 ∣ m := by
    have := h.mul_right (s-1)
    omega
  have hm3 : (k*m.totient) % 3 = 1 := by
    have := h.mul_right s
    omega
  rw [Nat.mul_mod] at hm3
  refine ⟨n3, ?_⟩
  rcases residues sq n3 with t|t
  · rw [t, mul_zero] at hm3
    omega
  · rw [t, mul_one, Nat.mod_mod] at hm3
    exact hm3

lemma last_class {s k : ℕ} (h : k*8192 ∣ 3*s+1) : s % 8192 = 5461 := by
  obtain ⟨i,hi⟩ := (dvd_mul_left 8192 k).trans h
  have he : s+2731 = 8192*(2731*i-s) := by omega
  omega

lemma complete_pair (h₁ : H1) (h₂ : H2) {o k : ℕ} (sq : Squarefree o)
    (n2 : ¬ 2 ∣ o) (hc : 14 ≤ o.primeFactors.card)
    (tail : ¬ 3 ∣ o ∨ 40000000 ≤ o.primeFactors.card)
    (he : k*o.totient+1 = o) : False := by
  obtain ⟨P,r,s,eo,sp,cp,lt,pr,ps,rs,hr,hs,sz,eq⟩ := pair_peel sq hc
  obtain ⟨m,em,sm,_,_,hm,_,tm,ha,e,et,a2,power⟩ := remove_one sq hc n2 he hs
  have ep : m = P*r := Nat.eq_of_mul_eq_mul_right ps.pos (em.symm.trans eo)
  have ep' : m.totient = P.totient*(r-1) :=
    Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt ps.one_lt) (tm.symm.trans eq)
  have dp : P ∣ o := by rw [eo, mul_assoc]; exact dvd_mul_right _ _
  have p2 : ¬ 2 ∣ P := fun t => n2 (t.trans dp)
  have p3 : ¬ 3 ∣ P ∨ 39999998 ≤ P.primeFactors.card := by
    rcases tail with h|h
    · exact Or.inl (fun t => h (t.trans dp))
    · exact Or.inr (by omega)
  have r2 : ¬ 2 ∣ r := fun t => n2 (t.trans (Nat.dvd_of_mem_primeFactors hr))
  have s2 : ¬ 2 ∣ s := fun t => n2 (t.trans (Nat.dvd_of_mem_primeFactors hs))
  have hp : 1 < P := by
    have hp0 := sp.ne_zero
    by_contra! h
    have : P = 1 := by omega
    simp [this] at cp
  let V := k*P.totient
  let D := V-P
  let F := P*V-D
  let A := k*m.totient-m
  have g : V*(r-1)*(s-1)+1 = P*r*s := by
    unfold V
    rw [mul_assoc k, mul_assoc k, ← eq, he, eo]
  have ratio := prefix_ratio sp p2 (show 3 ≤ r by have := pr.two_le; omega) lt
  have tp : 0 < P.totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨gt,low,force⟩ := force_quotient P P.totient r s k pr.one_lt rs hp tp ratio g
  have dsmall : D < P.totient := by unfold D V; omega
  have eg : A*(s-1) = P*r-1 := by rw [← ep]; exact e
  have tg : A*s+1 = V*(r-1) := by
    unfold V
    rw [mul_assoc, ← ep']
    exact et
  have cp' : 1 < P*r := by rw [← ep]; exact hm
  have cop : P.Coprime V := by
    have d := (Nat.gcd_dvd_left P V).mul_right r
    have dp' := d.mul_right s
    rw [← g] at dp'
    have h := Nat.dvd_sub dp' (((Nat.gcd_dvd_right P V).mul_right (r-1)).mul_right (s-1))
    rw [Nat.add_sub_cancel_left] at h
    exact Nat.dvd_one.mp h
  obtain ⟨hd,ap,dv,bnd,prog,exactS,er,es⟩ :=
    geometry pr.one_lt (by omega : r+2 ≤ s) r2 ha cp' g eg tg
  change (V+A)/D = r at er
  change (V+F/A)/D = s at es
  have ex (a : 3 ∣ A) : ¬ 3 ∣ m ∧ k % 3 = 1 := exceptional sm hm e et a
  by_cases a : A = 3
  · obtain ⟨nm,modk⟩ := ex (by rw [a])
    have np : ¬ 3 ∣ P := fun d => nm (ep.symm ▸ d.mul_right r)
    have nv : ¬ 3 ∣ V := by
      intro t
      have := t.mul_right (r-1)
      rw [a] at tg
      omega
    have k2 : 2 ≤ k := by
      by_contra! le
      have := Nat.mul_le_mul_right P.totient (show k ≤ 1 by omega)
      rw [one_mul] at this
      have := Nat.totient_le P
      omega
    have large : 3*P.totient < P := by
      have := Nat.mul_le_mul_right P.totient (show 4 ≤ k by omega)
      omega
    have cl : s % 8192 = 5461 := last_class (k:=k) (by rw [← a]; exact power)
    have test := h₁ P sp cp p2 np
    dsimp only at test
    rw [force] at test
    have step := test large modk hd dsmall cop nv (by rw [← a]; exact dv)
      (by rw [← a]; exact prog) (by rw [← a]; exact exactS)
    rw [a] at er es
    rw [er,es] at step
    exact step lt pr rs cl ps
  · have amin : 3 ≤ A := ha
    have odd : ¬ 2 ∣ A := a2
    have test := h₂ P sp cp p2 p3
    dsimp only at test
    rw [force] at test
    have step := test hd dsmall cop A (by omega) (fun d => (ex d).2) ap dv bnd prog exactS
    rw [er,es] at step
    exact step lt pr rs power ps

theorem main : H1 → H2 → OMA.R_oeis_a215486_R1_H2_R1_H2_R1.H3 := by
  intro h₁ h₂ n hn ho _ sq hc tail hz
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hz
  have he : k*n.totient+1=n := by rw [Nat.mul_comm k, ← hk]; omega
  obtain ⟨i,hi⟩ := ho
  exact complete_pair h₁ h₂ sq (by omega) hc tail he

end OMA.R_oeis_a215486_R1_H2_R1_H2_R1_H3_R1
