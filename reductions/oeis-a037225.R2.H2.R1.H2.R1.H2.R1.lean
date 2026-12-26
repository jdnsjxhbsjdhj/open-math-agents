import OMAReductions.R_oeis_a037225_R2_H2_R1_H2_R1

-- Reduction oeis-a037225.R2.H2.R1.H2.R1.H2.R1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A037225 (second conjecture)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373636
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373494
-- Related work on Lehmer completions: https://github.com/anaxia-research/eLhmr
-- Remove the two greatest primes r < s and retain their prefix P.
-- V = 2 phi(P), D = V-P. We factor (D*r-V)*(D*s-V) = P*V-D.
-- The smaller factor A is at least 5 and determines BOTH r and s.
-- For each P the first test has a single pair. In the second one we need
-- only divisors of P*V-D in a bounded interval and a fixed progression.

namespace OMA.R_oeis_a037225_R2_H2_R1_H2_R1_H2_R1

open Finset

/-- Exceptional factor 5. Both candidates are explicit functions of P. -/
def H1 : Prop :=
  ∀ P : ℕ, Squarefree P → 5 ≤ P.primeFactors.card → ¬ 2 ∣ P → ¬ 3 ∣ P →
    let V := 2*P.totient
    let D := V-P
    let F := P*V-D
    0 < D → P.Coprime V → ¬ 5 ∣ P → ¬ 5 ∣ V → 5 ∣ F → 2*D ∣ 5+P → D ∣ V+F/5 →
    let r := (V+5)/D
    let s := (V+F/5)/D
    (∀ p ∈ P.primeFactors, p < r) → r.Prime → r < s →
    s % 128 = 51 → ¬ s.Prime

/-- All other factors. The exact product, ordering, and parity cut the search. -/
def H2 : Prop :=
  ∀ P : ℕ, Squarefree P → 5 ≤ P.primeFactors.card → ¬ 2 ∣ P → ¬ 3 ∣ P →
    let V := 2*P.totient
    let D := V-P
    let F := P*V-D
    0 < D → P.Coprime V → ∀ A : ℕ, 7 ≤ A → ¬ 3 ∣ A → A < P → A ∣ F →
    A*(A+2*D) ≤ F → 2*D ∣ A+P → D ∣ V+F/A →
    let r := (V+A)/D
    let s := (V+F/A)/D
    (∀ p ∈ P.primeFactors, p < r) → r.Prime → r < s →
    128 ∣ A*s+1 → ¬ s.Prime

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

lemma gap_bound (m q T : ℕ) (hq : 5 ≤ q) (hm : 1 < m) (hne : q ≠ m)
    (ht : T % 3 = 0 ∨ T % 3 = 1) (e : 2*T*(q-1)+1 = m*q) :
    let h := 2*T-m
    5 ≤ h ∧ h*(q-1) = m-1 ∧ h*q+1 = 2*T ∧ ¬ 3 ∣ h := by
  intro h
  have step (x : ℕ) : x*(q-1)+x = x*q := by
    rw [← Nat.mul_succ, show (q-1).succ = q by omega]
  have hmT : m < 2*T := by
    by_contra hn
    have hmul := Nat.mul_le_mul_right (q-1) (show 2*T ≤ m by omega)
    have := step m
    omega
  have splitT : 2*T = m+h := by unfold h; omega
  have hqT : h*q+1 = 2*T := by
    have hmul : 2*T*q = m*q+h*q := by rw [splitT, Nat.add_mul]
    have := step (2*T)
    omega
  have hg : h*(q-1) = m-1 := by
    have := step h
    omega
  have hc : ¬ 3 ∣ h := by
    intro hd
    have : 3 ∣ h*q := hd.mul_right q
    omega
  have ho : ¬ 2 ∣ h := by
    intro hd
    have : 2 ∣ h*q := hd.mul_right q
    omega
  have hu : h ≠ 1 := by
    intro he
    rw [he, one_mul] at hg
    omega
  exact ⟨by omega, hg, hqT, hc⟩

lemma two_power {m : ℕ} (sq : Squarefree m) (hm : ¬ 2 ∣ m)
    (hc : 6 ≤ m.primeFactors.card) : 128 ∣ 2*m.totient := by
  have hh : 64 ∣ m.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
      Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul]
    have a : (∏ _p ∈ m.primeFactors, (2:ℕ)) ∣ ∏ p ∈ m.primeFactors, (p-1) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hp2 : ¬ 2 ∣ p := fun d => hm (d.trans (Nat.dvd_of_mem_primeFactors hp))
      omega
    rw [Finset.prod_const] at a
    exact (show 2^6 ∣ 2^m.primeFactors.card from pow_dvd_pow 2 hc).trans a
  omega

-- Modulo three a product of prime predecessors is either zero or one.
-- See also the parent reduction R2.H2.R1 and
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

lemma remove_one {o q : ℕ} (sq : Squarefree o) (hc : 7 ≤ o.primeFactors.card)
    (n3 : ¬ 3 ∣ o) (he : 2 * o.totient + 1 = o) (hq : q ∈ o.primeFactors) :
    ∃ m : ℕ, o=m*q ∧ Squarefree m ∧ m.primeFactors=o.primeFactors.erase q ∧
      6 ≤ m.primeFactors.card ∧ 1 < m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧
      o.totient=m.totient*(q-1) ∧
      let h := 2*m.totient-m
      5 ≤ h ∧ h*(q-1)=m-1 ∧ h*q+1=2*m.totient ∧ ¬ 3 ∣ h ∧ 128 ∣ h*q+1 := by
  obtain ⟨m,eo,sm,em,et⟩ := peel sq hq
  have dm : m ∣ o := by rw [eo]; exact dvd_mul_right _ _
  have dq := Nat.dvd_of_mem_primeFactors hq
  have n2 : ¬ 2 ∣ o := by omega
  have m2 : ¬ 2 ∣ m := fun e => n2 (e.trans dm)
  have m3 : ¬ 3 ∣ m := fun e => n3 (e.trans dm)
  have cc : 6 ≤ m.primeFactors.card := by rw [em,card_erase_of_mem hq]; omega
  have hm : 1 < m := by
    have hm0 := sm.ne_zero
    by_contra! h
    have : m = 1 := by omega
    simp [this] at cc
  have pr := Nat.prime_of_mem_primeFactors hq
  have hq5 : 5 ≤ q := by
    have := pr.two_le
    have q2 : ¬ 2 ∣ q := fun e => n2 (e.trans dq)
    have q3 : ¬ 3 ∣ q := fun e => n3 (e.trans dq)
    omega
  have hne : q ≠ m := by
    intro e
    have hh : q ∈ m.primeFactors := by rw [← e, pr.primeFactors]; simp
    rw [em] at hh
    exact (notMem_erase _ _) hh
  have g : 2*m.totient*(q-1)+1=m*q := by rw [mul_assoc, ← et, he, eo]
  obtain ⟨a,b,c,d⟩ := gap_bound m q m.totient hq5 hm hne
    (residues sm m3) g
  exact ⟨m,eo,sm,em,cc,hm,m2,m3,et,a,b,c,d,by rw [c]; exact two_power sm m2 cc⟩

lemma pair_peel {o : ℕ} (sq : Squarefree o) (hc : 7 ≤ o.primeFactors.card) :
    ∃ P r s : ℕ, o=P*r*s ∧ Squarefree P ∧ 5 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p < r) ∧ r.Prime ∧ s.Prime ∧ r < s ∧
      r ∈ o.primeFactors ∧ s ∈ o.primeFactors ∧ o.totient=P.totient*(r-1)*(s-1) := by
  have ho : o.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let s := o.primeFactors.max' ho
  have hs : s ∈ o.primeFactors := Finset.max'_mem _ ho
  obtain ⟨m, eo, sm, em, to'⟩ := peel sq hs
  have cm : 6 ≤ m.primeFactors.card := by
    rw [em, card_erase_of_mem hs]
    omega
  have hm : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let r := m.primeFactors.max' hm
  have hr : r ∈ m.primeFactors := Finset.max'_mem _ hm
  obtain ⟨P, ep, sp, ef, tm⟩ := peel sm hr
  have hrs : r ∈ o.primeFactors.erase s := em ▸ hr
  refine ⟨P, r, s, ?_, sp, ?_, ?_, Nat.prime_of_mem_primeFactors hr,
    Nat.prime_of_mem_primeFactors hs, Finset.lt_max'_of_mem_erase_max' _ ho hrs,
    (Finset.mem_erase.mp hrs).2, hs, ?_⟩
  · rw [eo, ep]
  · rw [ef, card_erase_of_mem hr]
    omega
  · intro p hp
    rw [ef] at hp
    exact Finset.lt_max'_of_mem_erase_max' _ hm hp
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
    (hro : ¬ 2 ∣ r) (ha : 5 ≤ A) (hm : 1 < P*r)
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

lemma exceptional {P V r s : ℕ} (e : 5*(s-1) = P*r-1)
    (hm : 1 < P*r) (et : 5*s+1 = V*(r-1)) (h : 128 ∣ 5*s+1) :
    ¬ 5 ∣ P ∧ ¬ 5 ∣ V ∧ s % 128 = 51 := by
  refine ⟨?_,?_,?_⟩
  · intro hp
    have := hp.mul_right r
    omega
  · intro hv
    have := hv.mul_right (r-1)
    omega
  · obtain ⟨k,hk⟩ := h
    have he : s+77 = 128*(77*k-3*s) := by omega
    omega

lemma complete_pair (h₁ : H1) (h₂ : H2) {o : ℕ} (sq : Squarefree o)
    (n3 : ¬ 3 ∣ o) (hc : 7 ≤ o.primeFactors.card) (he : 2*o.totient+1 = o) :
    False := by
  obtain ⟨P,r,s,eo,sp,cp,lt,pr,ps,rs,hr,hs,eq⟩ := pair_peel sq hc
  obtain ⟨m,em,_,_,_,hm,_,_,tm,ha,e,et,a3,h128⟩ := remove_one sq hc n3 he hs
  have pos := ps.pos
  have sm := ps.one_lt
  have ep : m = P*r := Nat.eq_of_mul_eq_mul_right pos (em.symm.trans eo)
  have ep' : m.totient = P.totient*(r-1) :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < s-1) (tm.symm.trans eq)
  have n2 : ¬ 2 ∣ o := by omega
  have dp : P ∣ o := by rw [eo, mul_assoc]; exact dvd_mul_right _ _
  have p2 : ¬ 2 ∣ P := fun t => n2 (t.trans dp)
  have p3 : ¬ 3 ∣ P := fun t => n3 (t.trans dp)
  have r2 : ¬ 2 ∣ r := fun t => n2 (t.trans (Nat.dvd_of_mem_primeFactors hr))
  have s2 : ¬ 2 ∣ s := fun t => n2 (t.trans (Nat.dvd_of_mem_primeFactors hs))
  let V := 2*P.totient
  let D := V-P
  let F := P*V-D
  let A := 2*m.totient-m
  have g : V*(r-1)*(s-1)+1 = P*r*s := by
    unfold V
    rw [mul_assoc 2, mul_assoc 2, ← eq, he, eo]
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
  by_cases a : A = 5
  · have j : 5*(s-1) = P*r-1 := by rw [← a]; exact eg
    have k : 5*s+1 = V*(r-1) := by rw [← a]; exact tg
    have l : 128 ∣ 5*s+1 := by rw [← a]; exact h128
    obtain ⟨p5,v5,c5⟩ := exceptional j cp' k l
    have step := h₁ P sp cp p2 p3 hd cop p5 v5 (by rw [← a]; exact dv)
      (by rw [← a]; exact prog) (by rw [← a]; exact exactS)
    dsimp only at step
    rw [a] at er es
    rw [er,es] at step
    exact step lt pr rs c5 ps
  · have a2 : ¬ 2 ∣ A := by
      intro t
      have := t.mul_right s
      change A*s+1 = 2*m.totient at et
      omega
    have a5 : 5 ≤ A := ha
    have step := h₂ P sp cp p2 p3 hd cop A (by omega) a3 ap dv bnd prog exactS
    dsimp only at step
    rw [er,es] at step
    exact step lt pr rs h128 ps

theorem main : H1 → H2 → OMA.R_oeis_a037225_R2_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n _ sq n3 hc he
  exact complete_pair h₁ h₂ sq n3 hc (by rw [he])

end OMA.R_oeis_a037225_R2_H2_R1_H2_R1_H2_R1
