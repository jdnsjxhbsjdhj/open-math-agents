import OMAReductions.R_oeis_a003459_R1

-- Credit: @Genbox
-- See Slinko, Absolute Primes, Theorem 3 (https://arxiv.org/abs/1811.08613).
-- The additional (1,9) exclusion follows from the sextic factorization in no19.
-- For every maximal decimal period t ≤ n at a prime ≥ 11, period_bound
-- forces 10^100 * t < n. The two certificates use the Lucas criterion.
-- The digit decomposition adapts @woud420's R1 on this step.
-- The position estimate and field argument build on @kimihiro64's R1.H1 proof.
namespace OMA.R_oeis_a003459_R1_H2_R2

private theorem position_perm {j k : ℕ} (hj : j ≤ k) (a b : ℕ) :
    (List.replicate j a ++ b :: List.replicate (k-j) a).Perm (b :: List.replicate k a) := by
  have e : j+(k-j)=k := by omega
  conv_rhs => rw [← e,List.replicate_add]
  exact List.perm_middle

set_option maxRecDepth 8192 in
private theorem at_least_four_digits {p : ℕ} (hp : 991 < p)
    (hperm : ∀ l : List ℕ, l.Perm (Nat.digits 10 p) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    4 ≤ (Nat.digits 10 p).length := by
  by_contra! hs
  have hb := Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide)
  have hh : (10:ℕ) ^ (Nat.digits 10 p).length ≤ 10^3 := Nat.pow_le_pow_right (by decide) (by omega)
  have h1000 : p < 1000 := by norm_num at hh; omega
  have hp' := hperm _ (List.Perm.refl _)
  rw [Nat.ofDigits_digits] at hp'
  have small : ∀ i : Fin 8, (992+i.val).Prime → 992+i.val = 997 := by decide
  let i : Fin 8 := ⟨p-992,by omega⟩
  have he : 992+i.val = p := by dsimp [i]; omega
  have eq := small i (he ▸ hp')
  have hp997 : p = 997 := by omega
  rw [hp997] at hperm
  exact (by decide : ¬(Nat.ofDigits (α := ℕ) 10 [9,9,7]).Prime)
    (hperm [9,9,7] (by decide))

private theorem repunit_mul (k a : ℕ) :
    Nat.ofDigits (α := ℕ) 10 (List.replicate k a) =
      a * Nat.ofDigits (α := ℕ) 10 (List.replicate k 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ,List.replicate_succ,Nat.ofDigits_cons,Nat.ofDigits_cons,ih]; ring

private theorem repunit_formula (k : ℕ) :
    Nat.ofDigits (α := ℕ) 10 (List.replicate k 1) = (10^k-1)/9 := by
  have h : 9 * Nat.ofDigits (α := ℕ) 10 (List.replicate k 1) + 1 = 10^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ,← ih]; ring
  omega

private theorem near_repdigit_alternative {p : ℕ} (hp : 991 < p)
    (hperm : ∀ l : List ℕ, l.Perm (Nat.digits 10 p) → (Nat.ofDigits (α := ℕ) 10 l).Prime)
    (digits : ∀ x ∈ Nat.digits 10 p, x ∈ ([1,3,7,9] : List ℕ))
    (shape : ∃ a : ℕ, (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count a + 1) :
    (∃ k : ℕ, p = (10^k-1)/9) ∨
    ∃ k a b : ℕ, a ∈ ([1,3,7,9] : List ℕ) ∧ b ∈ ([1,3,7,9] : List ℕ) ∧ a ≠ b ∧
      (Nat.digits 10 p).Perm (b :: List.replicate k a) ∧ 3 ≤ k := by
  let l := Nat.digits 10 p
  have hl : 4 ≤ l.length := at_least_four_digits hp hperm
  obtain ⟨a,ha⟩ := shape
  change l.length ≤ l.count a + 1 at ha
  have am : a ∈ l := List.count_pos_iff.mp (by omega)
  have ad := digits a am
  by_cases h : ∀ x ∈ l, a = x
  · left
    have eqcount := List.count_eq_length.mpr h
    have hrep := List.replicate_count_eq_of_count_eq_length eqcount
    have hval : p = a * Nat.ofDigits (α := ℕ) 10 (List.replicate (l.count a) 1) := by
      calc p = Nat.ofDigits (α := ℕ) 10 l := (Nat.ofDigits_digits ..).symm
           _ = _ := (congrArg (Nat.ofDigits (α := ℕ) 10) hrep).symm.trans (repunit_mul _ _)
    have pprime := hperm _ (List.Perm.refl _)
    rw [Nat.ofDigits_digits] at pprime
    have a1 : a = 1 := by
      rcases (Nat.dvd_prime pprime).mp ⟨_,hval⟩ with e|e
      · exact e
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at ad
        omega
    exact ⟨l.count a,by simpa [a1,repunit_formula] using hval⟩
  · right
    push Not at h
    obtain ⟨b,bl,ab⟩ := h
    let k := (l.erase b).length
    have ec : (l.erase b).count a = (l.erase b).length := by
      have c := List.count_le_length (a := a) (l := l.erase b)
      rw [List.count_erase_of_ne ab, List.length_erase_of_mem bl] at c ⊢
      omega
    have he := List.replicate_count_eq_of_count_eq_length ec
    rw [ec] at he
    have pm : l.Perm (b :: List.replicate k a) := by
      dsimp only [k]; rw [he]; exact List.perm_cons_erase bl
    have bdig := digits b bl
    have lo : 3 ≤ k := by have := pm.length_eq; simp only [List.length_cons,List.length_replicate] at this; omega
    exact ⟨k,a,b,ad,bdig,ab,pm,lo⟩

private theorem digit_range {a : ℕ} (h : a ∈ ([1,3,7,9] : List ℕ)) : 0 < a ∧ a ≤ 9 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

private theorem positive_digits_lower (l : List ℕ) (hne : l ≠ [])
    (h : ∀ a ∈ l, 0 < a) : 10^(l.length-1) ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons d t ih =>
    have hd : 0 < d := h d (by simp)
    by_cases ht : t = []
    · subst t; simp [Nat.ofDigits_cons]; omega
    · have htail := ih ht (fun a ha => h a (by simp [ha]))
      have hlen : 0 < t.length := by
        cases t with
        | nil => exact (ht rfl).elim
        | cons x xs => simp
      rw [List.length_cons, Nat.add_sub_cancel, Nat.ofDigits_cons]
      have he : t.length = (t.length-1)+1 := by omega
      calc
        10^t.length = 10 * 10^(t.length-1) := by
          conv_lhs => rw [he, pow_succ]
          ring
        _ ≤ 10 * Nat.ofDigits 10 t := Nat.mul_le_mul_left _ htail
        _ ≤ d + 10 * Nat.ofDigits 10 t := by omega


private theorem atPosition {k a b j : ℕ} (hj : j ≤ k) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits 10 l).Prime) :
    ∃ v : ℕ, v.Prime ∧ 10^k ≤ v ∧ v+a*10^j = a*((10^(k+1)-1)/9)+b*10^j := by
  let l := List.replicate j a ++ b :: List.replicate (k-j) a
  have pm : l.Perm (b :: List.replicate k a) := position_perm hj a b
  have hl := pm.length_eq
  simp only [List.length_cons, List.length_replicate] at hl
  refine ⟨Nat.ofDigits 10 l, hp l pm, ?_, ?_⟩
  · have hn : l ≠ [] := by intro h; simp [h] at hl
    have hg : ∀ d ∈ l, 0 < d := by
      intro d hd
      have hh := pm.mem_iff.mp hd
      simp only [List.mem_cons, List.mem_replicate] at hh
      rcases hh with rfl | ⟨_,rfl⟩
      · exact hb
      · exact ha
    simpa [hl] using positive_digits_lower l hn hg
  · have hr := repunit_mul (k+1) a
    rw [repunit_formula] at hr
    have he : List.replicate (k+1) a =
        List.replicate j a ++ a :: List.replicate (k-j) a := by
      rw [← List.replicate_succ, ← List.replicate_add, show j+(k-j+1)=k+1 by omega]
    dsimp [l]
    rw [← hr, he, Nat.ofDigits_append, Nat.ofDigits_append, List.length_replicate,
      Nat.ofDigits_cons, Nat.ofDigits_cons]
    ring

private theorem notSmall {k a b : ℕ} (hk : 3 ≤ k) (ha : a ∈ ([1,3,7,9] : List ℕ))
    (hb : b ∈ ([1,3,7,9] : List ℕ)) (hne : a ≠ b)
    (hp : ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits 10 l).Prime) :
    17 ≤ k := by
  have table : ∀ r : Fin 14, ∀ x ∈ ([1,3,7,9] : List ℕ), ∀ y ∈ ([1,3,7,9] : List ℕ),
      x ≠ y → ∃ j ∈ List.range (r.val+4), ∃ q ∈ ([3,7,11,13,17,19,23,29,31,43,47,131] : List ℕ),
        (x*((10^(r.val+4)-1)/9)+y*10^j)%q = (x*10^j)%q := by decide +kernel
  by_contra hn
  obtain ⟨j,hj,q,hq,he⟩ := table ⟨k-3, by omega⟩ a ha b hb hne
  dsimp only at hj he
  rw [show k-3+4 = k+1 by omega] at hj he
  obtain ⟨v,hv,hl,hr⟩ := atPosition (Nat.le_of_lt_succ (List.mem_range.mp hj))
    (digit_range ha).1 (digit_range hb).1 hp
  have hm : v + a*10^j ≡ 0 + a*10^j [MOD q] := by rw [hr,zero_add]; exact he
  have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hm)
  have := Nat.pow_le_pow_right (by decide : 0 < 10) hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hv.eq_one_or_self_of_dvd q hd with h|h <;> omega

-- The period t may be much smaller than q-1. Equal t-th powers would
-- give a position where the permuted number is a proper multiple of q.
private theorem periodTest {k a b : ℕ} (ha : a ∈ ([1,3,7,9] : List ℕ))
    (hb : b ∈ ([1,3,7,9] : List ℕ)) (hab : a ≠ b)
    (hp : ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits 10 l).Prime) :
    ∀ q t : ℕ, q.Prime → 11 ≤ q → q < 10^k → 0 < t → t ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod q) t →
      ((a : ZMod q) * ↑((10^(k+1)-1)/9 : ℕ))^t ≠ ((a : ZMod q) - b)^t := by
  intro q t hq h11 hlt ht htk hroot he
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : NeZero t := ⟨by omega⟩
  obtain ⟨ha0,ha9⟩ := digit_range ha
  obtain ⟨hb0,hb9⟩ := digit_range hb
  have hd : (a : ZMod q) - b ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_natCast_iff' a b q).mp (sub_eq_zero.mp h)
    rw [Nat.mod_eq_of_lt (by omega : a < q), Nat.mod_eq_of_lt (by omega : b < q)] at hh
    exact hab hh
  let R : ℕ := (10^(k+1)-1)/9
  let z := ((a : ZMod q) * R) / ((a : ZMod q) - b)
  have hz : z^t = 1 := by
    dsimp [z, R]
    rw [div_pow, he, div_self (pow_ne_zero _ hd)]
  obtain ⟨j,hj,hzj⟩ := hroot.eq_pow_of_pow_eq_one hz
  obtain ⟨v,hv,hl,hr⟩ := atPosition (by omega : j ≤ k) ha0 hb0 hp
  change v + a * 10^j = a*R + b*10^j at hr
  have hcast := congrArg (fun x : ℕ => (x : ZMod q)) hr
  push_cast at hcast
  have hz' := (eq_div_iff hd).mp hzj
  have zero : (v : ZMod q) = 0 := by linear_combination hcast - hz'
  have := hv.eq_one_or_self_of_dvd q ((ZMod.natCast_eq_zero_iff v q).mp zero)
  omega

private theorem repEq (n : ℕ) : 9*((10^n-1)/9)+1 = (10:ℕ)^n := by
  have hm := Nat.ModEq.pow n (by decide : 10 ≡ 1 [MOD 9])
  rw [one_pow] at hm
  have hp : 0 < (10:ℕ)^n := by positivity
  have h := (Nat.modEq_iff_dvd' hp).mp hm.symm
  rw [Nat.mul_div_cancel' h, Nat.sub_add_cancel hp]


private theorem forceLength {k a b : ℕ} (hk : 17 ≤ k) (ha : a ∈ ([1,3,7,9] : List ℕ))
    (hb : b ∈ ([1,3,7,9] : List ℕ)) (hne : a ≠ b)
    (test : ∀ q t : ℕ, q.Prime → 11 ≤ q → q < 10^k → 0 < t → t ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod q) t →
      ((a : ZMod q) * ↑((10^(k+1)-1)/9 : ℕ))^t ≠ ((a : ZMod q) - b)^t) :
    ∀ p : ℕ, p.Prime → 11 ≤ p → p-1 ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod p) (p-1) → p-1 ∣ k+1 := by
  intro p hq h11 hlen hroot
  let _ : Fact p.Prime := ⟨hq⟩
  have he (i : ℕ) (hi : 1 ≤ i) : i+2 < 10^i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have hlt : p < 10^k := by have := he k (by omega); omega
  have hf := test p (p-1) hq h11 hlt (by omega) hlen hroot
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    obtain ⟨ha0,ha9⟩ := digit_range ha
    have := Nat.le_of_dvd ha0 ((ZMod.natCast_eq_zero_iff a p).mp h)
    omega
  have hR : (↑((10^(k+1)-1)/9 : ℕ) : ZMod p) = 0 := by
    by_contra hn
    have h : (a : ZMod p) - b ≠ 0 := by
      intro hx
      have hh := (ZMod.natCast_eq_natCast_iff' a b p).mp (sub_eq_zero.mp hx)
      have := digit_range ha
      have := digit_range hb
      rw [Nat.mod_eq_of_lt (by omega : a < p), Nat.mod_eq_of_lt (by omega : b < p)] at hh
      exact hne hh
    exact hf ((ZMod.pow_card_sub_one_eq_one (mul_ne_zero ha0 hn)).trans
      (ZMod.pow_card_sub_one_eq_one h).symm)
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) (repEq (k+1))
  push_cast at hcast
  rw [hR, mul_zero, zero_add] at hcast
  exact hroot.dvd_of_pow_eq_one (k+1) hcast.symm

-- A prime pair q, 2*q+1 contributes the whole factor q to the length.
-- Only powers with exponents 2 and q need to be tested.
private theorem pairRoot {q : ℕ} (hq : q.Prime) (hp : (2*q+1).Prime)
    (hl : 11 ≤ q) (he : 10^q % (2*q+1) = 2*q)
    (h2 : 100 % (2*q+1) ≠ 1) :
    IsPrimitiveRoot (10 : ZMod (2*q+1)) (2*q) := by
  let _ : Fact (Nat.Prime (2*q+1)) := ⟨hp⟩
  let z : ZMod (2*q+1) := 10
  have hz : z ≠ 0 := by
    change (10 : ZMod (2*q+1)) ≠ 0
    intro h
    have hc : ((10:ℕ) : ZMod (2*q+1)) = 0 := by simpa
    have := Nat.le_of_dvd (by decide : 0 < 10) ((ZMod.natCast_eq_zero_iff 10 _).mp hc)
    omega
  have fail (e : ℕ) (h : 10^e % (2*q+1) ≠ 1) : z^e ≠ 1 := by
    intro bad
    have hc : ((10^e:ℕ) : ZMod (2*q+1)) = ↑(1:ℕ) := by push_cast; exact bad
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
    exact h (hm.trans (Nat.mod_eq_of_lt (by omega)))
  have ht : z^(2*q) = 1 := ZMod.pow_card_sub_one_eq_one hz
  obtain ⟨r,s,hr,hs,hrs⟩ := Nat.dvd_mul.mp (orderOf_dvd_of_pow_eq_one ht)
  rcases (Nat.dvd_prime hq).mp hs with hs'|hs'
  · have hd : orderOf z ∣ 2 := by rw [← hrs, hs', mul_one]; exact hr
    exact (fail 2 h2 (orderOf_dvd_iff_pow_eq_one.mp hd)).elim
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hr with hr'|hr'
  · have hd : orderOf z ∣ q := by rw [← hrs, hr', one_mul]; exact hs
    exact (fail q (by omega) (orderOf_dvd_iff_pow_eq_one.mp hd)).elim
  have heq : orderOf z = 2*q := by rw [← hrs,hr',hs']
  have h := IsPrimitiveRoot.orderOf z
  rw [heq] at h
  exact h

-- One factorial checks both numbers against every possible small divisor.
private theorem trial {x M : ℕ} (hx : 1 < x) (hb : x < 1024^2)
    (hd : x ∣ M) (hc : Nat.gcd M (Nat.factorial 1024) = 1) : x.Prime := by
  by_contra h
  have ha := Nat.minFac_sq_le_self (by omega : 0 < x) h
  have hl := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (lt_of_le_of_lt ha hb)
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have he := Nat.dvd_gcd (dvd_trans (Nat.minFac_dvd x) hd) (Nat.dvd_factorial hp.pos hl.le)
  rw [hc, Nat.dvd_one] at he
  exact hp.ne_one he

private theorem buildLength {k : ℕ}
    (force : ∀ p : ℕ, p.Prime → 11 ≤ p → p-1 ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod p) (p-1) → p-1 ∣ k+1)
    (qs : List ℕ) (L : ℕ) (hL : L ∣ k+1) :
    qs.foldl (fun L q : ℕ =>
    if 11 ≤ q ∧ 2*q+1 < 1024^2 ∧
       ((q ≤ 1024 ∧ q.Prime ∧ (2*q+1).Prime) ∨
         Nat.gcd (q*(2*q+1)) (Nat.factorial 1024) = 1) ∧
       10^q % (2*q+1) = 2*q ∧ 100 % (2*q+1) ≠ 1 ∧ 2*q ≤ L ∧ L % q ≠ 0 then L*q else 1) L ∣ k+1 := by
  induction qs generalizing L with
  | nil => exact hL
  | cons q qs ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · next h =>
        obtain ⟨hl, hb, ht, he, h2, hu, hm⟩ := h
        have hprime : q.Prime ∧ (2*q+1).Prime := by
          rcases ht with h|ht
          · exact h.2
          · exact ⟨trial (by omega) (by omega) (dvd_mul_right q _) ht,
              trial (by omega) hb (dvd_mul_left _ q) ht⟩
        have hbound := Nat.le_of_dvd (by omega : 0 < k+1) hL
        have hd : 2*q ∣ k+1 := force (2*q+1) hprime.2 (by omega) (by omega)
          (pairRoot hprime.1 hprime.2 hl he h2)
        have hq : q ∣ k+1 := dvd_trans (dvd_mul_left q _) hd
        have hc := hprime.1.coprime_iff_not_dvd.mpr (show ¬ q ∣ L from
          fun h => hm (Nat.mod_eq_zero_of_dvd h))
        exact hc.symm.mul_dvd_of_dvd_of_dvd hL hq
    · exact one_dvd _

private theorem firstPeriods {k : ℕ} (hk : 17 ≤ k)
    (force : ∀ p : ℕ, p.Prime → 11 ≤ p → p-1 ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod p) (p-1) → p-1 ∣ k+1) :
    144 ∣ k+1 := by
  have hr : IsPrimitiveRoot (10 : ZMod 19) 18 := by
    apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel)
    intro l hl hu
    exact (by decide +kernel : ∀ i : Fin 18, 0 < i.val → (10 : ZMod 19)^i.val ≠ 1) ⟨l,hu⟩ hl
  have hs : IsPrimitiveRoot (10 : ZMod 17) 16 := by
    apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel)
    intro l hl hu
    exact (by decide +kernel : ∀ i : Fin 16, 0 < i.val → (10 : ZMod 17)^i.val ≠ 1) ⟨l,hu⟩ hl
  have h16 : 16 ∣ k+1 := force 17 (by decide) (by decide) (by omega) hs
  have h18 : 18 ∣ k+1 := force 19 (by decide) (by decide) (by omega) hr
  exact Nat.lcm_dvd h16 h18

-- The period forces a zero digit sum for the unperturbed repdigit.
-- Replacing one digit by another in the same class modulo 3 is impossible.
private theorem pairTest {k a b : ℕ} (hk : 17 ≤ k) (hn : 18 ∣ k+1)
    (ha : a ∈ ([1,3,7,9] : List ℕ)) (hb : b ∈ ([1,3,7,9] : List ℕ))
    (hp : ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits 10 l).Prime) :
    a % 3 ≠ b % 3 ∧ ¬ (a = 9 ∧ b = 1) := by
  obtain ⟨v,hv,hl,hr⟩ := atPosition (Nat.zero_le k) (digit_range ha).1 (digit_range hb).1 hp
  rw [pow_zero,mul_one,mul_one] at hr
  have he := repEq (k+1)
  have hlo : 100 ≤ v := le_trans (Nat.pow_le_pow_right (by decide : 0 < 10)
      (by omega : 2 ≤ k)) hl
  obtain ⟨m,hm⟩ := hn
  constructor
  · intro hc
    have hu := (show 10^18 ≡ 1 [MOD 27] by decide).pow m
    rw [← pow_mul, ← hm, one_pow, ← he] at hu
    have hd : 3 ∣ (10^(k+1)-1)/9 := by unfold Nat.ModEq at hu; omega
    have hzero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd a)
    have hmod : v+a ≡ 0+b [MOD 3] := by rw [hr]; exact hzero.add_right b
    have hdv := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel (show a ≡ b [MOD 3] from hc) hmod)
    have := hv.eq_one_or_self_of_dvd 3 hdv
    omega
  · rintro ⟨rfl,rfl⟩
    let x := 10^(9*m)
    have h1 : 2 ≤ 9*m := by omega
    have h2 : 100 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 10) h1
    have hx : 10^(k+1) = x^2 := by rw [show k+1 = 9*m*2 by omega, pow_mul]
    have hsq : v+9 = x^2 := by omega
    have hfac : v = (x-3)*(x+3) := by
      have h := Nat.sub_add_cancel (show 3 ≤ x by omega)
      nlinarith
    have hh := hv.eq_one_or_self_of_dvd (x-3) ⟨x+3,hfac⟩
    have hlt : x-3 < v := by
      rw [hfac]
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < x+3 by omega) (show 0 < x-3 by omega)
    omega


-- Factoring nine times a permutation suffices if both factors exceed nine.
private theorem splitNine {v u w : ℕ} (hv : v.Prime) (hu : 9 < u) (hw : 9 < w)
    (h : 9*v = u*w) : False := by
  have hd : v ∣ u*w := h ▸ dvd_mul_left v 9
  rcases hv.dvd_mul.mp hd with d | d
  · have hl := Nat.le_of_dvd (show 0 < u by omega) d
    have := calc 9*v ≤ 9*u := Nat.mul_le_mul_left _ hl
                 _ < w*u := Nat.mul_lt_mul_of_pos_right hw (by omega)
    rw [mul_comm w, h] at this
    exact (lt_irrefl _ this)
  · have hl := Nat.le_of_dvd (show 0 < w by omega) d
    have := calc 9*v ≤ 9*w := Nat.mul_le_mul_left _ hl
                 _ < u*w := Nat.mul_lt_mul_of_pos_right hu (by omega)
    rw [h] at this
    exact (lt_irrefl _ this)

-- At one third of the length, a single 7 among nines gives
-- x^3 - 2*x - 1 = (x+1)*(x^2-x-1), with x = 10^((k+1)/3).
private theorem no97 {k : ℕ} (hk : 17 ≤ k) (hn : 18 ∣ k+1)
    (hp : ∀ l : List ℕ, l.Perm (7 :: List.replicate k 9) → (Nat.ofDigits 10 l).Prime) :
    False := by
  obtain ⟨m,hm⟩ := hn
  obtain ⟨v,hv,_,hr⟩ := atPosition (by omega : 6*m ≤ k) (by decide : 0 < 9)
    (by decide : 0 < 7) hp
  have he := repEq (k+1)
  have heq : 10^(k+1) = (10^(6*m))^3 := by rw [← pow_mul, show 6*m*3 = k+1 by omega]
  have hx : 10 ≤ 10^(6*m) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ 6*m)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hx
  rw [heq,hz] at he
  rw [heq,hz] at hr
  apply splitNine (u := 9*(11+z)) (w := 89+19*z+z^2) hv (by omega) (by omega)
  nlinarith only [he,hr]

-- For one 9 among ones, use x = 10^((k+1)/6) and put the 9 at x^2.
-- The factors of x^6 + 72*x^2 - 1 are x^3 + 8*x ± (4*x^2 - 1).
private theorem no19 {k : ℕ} (hk : 17 ≤ k) (hn : 18 ∣ k+1)
    (hp : ∀ l : List ℕ, l.Perm (9 :: List.replicate k 1) → (Nat.ofDigits 10 l).Prime) :
    False := by
  obtain ⟨m,hm⟩ := hn
  obtain ⟨v,hv,_,hr⟩ := atPosition (by omega : 6*m ≤ k) (by decide : 0 < 1)
    (by decide : 0 < 9) hp
  have he := repEq (k+1)
  have heq : 10^(k+1) = (10^(3*m))^6 := by rw [← pow_mul, show 3*m*6 = k+1 by omega]
  have hx : 10 ≤ 10^(3*m) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ 3*m)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hx
  rw [heq,hz] at he
  rw [show 6*m = 3*m*2 by omega, pow_mul, heq, hz] at hr
  apply splitNine (u := (10+z)^3+4*(10+z)^2+79+8*z)
    (w := (10+z)^2*(6+z)+81+8*z) hv (by omega) (by omega)
  nlinarith only [he,hr]


-- Bounded repeated squaring and the Lucas criterion certify both primes and periods.
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private theorem period_certificates :
    ((1467 * 2^336 + 1 : ℕ).Prime ∧
      IsPrimitiveRoot (10 : ZMod (1467 * 2^336 + 1)) (1467 * 2^336)) ∧
    ((354 * 5^144 + 1 : ℕ).Prime ∧
      IsPrimitiveRoot (10 : ZMod (354 * 5^144 + 1)) (354 * 5^144)) := by
  let tenRem (p k : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f e =>
        let x := f (e/2)
        if e%2 = 0 then x*x % p else x*x*10 % p) k
  have step (p k e : ℕ) : tenRem p (k+1) e =
      (let x := tenRem p k (e/2)
       if e%2 = 0 then x*x % p else x*x*10 % p) := rfl
  have tenRem_cast {p k e : ℕ} (h : e < 2^k) :
      (Nat.cast (tenRem p k e) : ZMod p) = (10 : ZMod p)^e := by
    induction k generalizing e with
    | zero =>
      rw [pow_zero] at h
      rw [show e = 0 by omega, pow_zero]
      exact Nat.cast_one (R := ZMod p)
    | succ k ih =>
      rw [pow_succ] at h
      have hh := ih (e := e/2) (by omega)
      rw [step]
      split
      · rw [ZMod.natCast_mod, Nat.cast_mul, hh, ← pow_add, show e/2+e/2 = e by omega]
      · rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hh, ← pow_add, Nat.cast_ofNat,
          ← pow_succ, show e/2+e/2+1 = e by omega]

  have certified {t : ℕ} (ht : 0 < t) (hb : t < 2^352)
      (he : tenRem (t+1) 352 t = 1)
      (hf : ∀ q : ℕ, q.Prime → q ∣ t → tenRem (t+1) 352 (t/q) % (t+1) ≠ 1) :
      (t+1).Prime ∧ IsPrimitiveRoot (10 : ZMod (t+1)) t := by
    have ha : (10 : ZMod (t+1))^t = 1 := by
      rw [← tenRem_cast hb, he, Nat.cast_one]
    have hd : ∀ q : ℕ, q.Prime → q ∣ t → (10 : ZMod (t+1))^(t/q) ≠ 1 := by
      intro q hq hqt bad
      have hcast : (Nat.cast (tenRem (t+1) 352 (t/q)) : ZMod (t+1)) = ↑(1:ℕ) := by
        rw [tenRem_cast ((Nat.div_le_self t q).trans_lt hb),bad,Nat.cast_one]
      exact hf q hq hqt (((ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast).trans
        (Nat.mod_eq_of_lt (by omega)))
    refine ⟨lucas_primality (t+1) 10 ha hd, ?_⟩
    have hr := IsPrimitiveRoot.orderOf (10 : ZMod (t+1))
    rwa [orderOf_eq_of_pow_and_pow_div_prime ht ha hd] at hr
  constructor
  · apply certified (by decide) (by decide) (by unfold tenRem; decide +kernel)
    intro q hq hd
    rw [show 1467 = 3*3*163 by decide, hq.dvd_mul, hq.dvd_mul, hq.dvd_mul] at hd
    have hf : q = 3 ∨ q = 163 ∨ q = 2 := by
      rcases hd with ((hh|hh)|hh)|hh
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow hh)))
    rcases hf with rfl|rfl|rfl <;> unfold tenRem <;> decide +kernel
  · apply certified (by decide) (by decide) (by unfold tenRem; decide +kernel)
    intro q hq hd
    rw [show 354 = 2*3*59 by decide, hq.dvd_mul, hq.dvd_mul, hq.dvd_mul] at hd
    have hf : q = 2 ∨ q = 3 ∨ q = 59 ∨ q = 5 := by
      rcases hd with ((hh|hh)|hh)|hh
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh)))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow hh))))
    rcases hf with rfl|rfl|rfl|rfl <;> unfold tenRem <;> decide +kernel

private theorem noForty {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p)
    (ht : IsPrimitiveRoot (10 : ZMod p) (p-1)) (h8 : 8 ∣ p-1) (h5 : 5 ∣ p-1) :
    False := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ha : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl (by omega))
  have hb : IsSquare (5 : ZMod p) := by
    have hz : (↑(5 : ℕ) : ZMod p) ≠ 0 := by
      intro he
      have := Nat.le_of_dvd (by decide : 0 < 5) ((ZMod.natCast_eq_zero_iff 5 _).mp he)
      omega
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 5), ← legendreSym.eq_one_iff' p hz,
      legendreSym.quadratic_reciprocity_one_mod_four (by decide : (5:ℕ)%4 = 1) (by omega),
      legendreSym.mod 5 (p:ℤ), show (p:ℤ) % (↑(5:ℕ)) = 1 by omega]
    simp
  have hs : IsSquare (10 : ZMod p) := by
    rw [show (10 : ZMod p) = 2 * 5 by norm_num]
    exact ha.mul hb
  obtain ⟨u,hu⟩ := hs
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, zero_mul] at hu
    exact ht.ne_zero (by omega) hu
  have he : (10 : ZMod p)^((p-1)/2) = 1 := by
    rw [hu, ← pow_two, ← pow_mul, show 2*((p-1)/2) = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hu0
  have := Nat.le_of_dvd (show 0 < (p-1)/2 by omega) (ht.dvd_of_pow_eq_one _ he)
  omega

private theorem leftover {p a b t r : ℕ} (hp : p.Prime) (ht : ¬ p^a ∣ t)
    (hd : p^(a+b) ∣ t*r) : p^(b+1) ∣ r := by
  have first {s : ℕ} (hh : p^a ∣ t*s) : p ∣ s := by
    by_contra hb
    exact ht (((hp.coprime_iff_not_dvd.mpr hb).pow_left a).dvd_of_dvd_mul_right hh)
  induction b generalizing r with
  | zero =>
    rw [pow_one]
    exact first hd
  | succ b ih =>
    have hh := first (dvd_trans (pow_dvd_pow p (by omega : a ≤ a+b.succ)) hd)
    obtain ⟨s,rfl⟩ := hh
    rw [← Nat.add_assoc, pow_succ', mul_left_comm] at hd
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih (Nat.dvd_of_mul_dvd_mul_left hp.pos hd))

private theorem period_bound {n : ℕ} (hl : 10^110 < n)
    (force : ∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ n →
      IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ n) :
    2^336 ∣ n ∧ 5^144 ∣ n ∧
    ∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ n →
      IsPrimitiveRoot (10 : ZMod q) (q-1) → 10^100 * (q-1) < n := by
  obtain ⟨periodTwo,periodFive⟩ := period_certificates
  have ht : 2^336 ∣ n := by
    have d := force _ periodTwo.1 (by decide +kernel)
      (le_trans (by decide +kernel) hl.le) periodTwo.2
    exact dvd_trans (dvd_mul_left (2^336) 1467) d
  have hf : 5^144 ∣ n := by
    have d := force _ periodFive.1 (by decide +kernel)
      (le_trans (by decide +kernel) hl.le) periodFive.2
    exact dvd_trans (dvd_mul_left (5^144) 354) d
  refine ⟨ht,hf,?_⟩
  intro q hq h11 hqn hroot
  obtain ⟨r,hr⟩ := force q hq h11 hqn hroot
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun he => by
    rw [he, mul_zero] at hr
    exact (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hl)) hr)
  rw [hr] at ht hf ⊢
  rw [mul_comm (10^100)]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 11) h11))
  by_cases h8 : 8 ∣ q-1
  · have h5 : ¬ 5^1 ∣ q-1 := by
      rw [pow_one]
      exact noForty hq h11 hroot h8
    have he := leftover (a := 1) (b := 143) (by decide +kernel : Nat.Prime 5) h5 hf
    exact lt_of_lt_of_le (by decide +kernel : 10^100 < 5^144) (Nat.le_of_dvd hr0 he)
  · have he := leftover (a := 3) (b := 333) (by decide +kernel : Nat.Prime 2) h8 ht
    exact lt_of_lt_of_le (by decide +kernel : 10^100 < 2^334) (Nat.le_of_dvd hr0 he)

-- The same large divisor D works for every admissible length. Starting at
-- lcm(16,18), each verified pair q, 2*q+1 contributes another factor q.
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem period_stride :
    ∃ D : ℕ, 10^10440 < D ∧ D < 10^10441 ∧ 10^144 ∣ D ∧
    ∀ k : ℕ, 144 ∣ k+1 →
    (∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ k+1) →
    D ∣ k+1 ∧ 2^336 ∣ k+1 ∧ 5^144 ∣ k+1 ∧
    ∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ k+1 ∧ 10^100 * (q-1) < k+1 := by
  let qs : List ℕ :=
    [11,23,29,83,89,131,191,251,431,443,491,
     509,683,743,809,911,1031,1049,1103,1223,1229,1289,
     1409,1451,1511,1583,1811,1889,1931,2003,2063,2069,2129,
     2351,2543,2549,2903,2963,2969,3023,3329,3389,3449,3491,
     3623,3803,3851,3863,3911,4211,4271,4349,4391,4409,4871,
     4943,5003,5051,5171,5231,5303,5711,5849,5903,6131,6263,
     6269,6323,6329,6449,6491,6551,6563,6983,7043,7103,7151,
     7211,7349,7643,7649,7691,7823,7883,8069,8111,8243,8663,
     8951,8969,9029,9371,9629,9689,9791,10091,10163,10271,10331,
     10529,10589,10691,10709,10883,11171,11369,11471,11549,11783,11831,
     11909,12011,12203,12263,12329,12671,12791,12923,13049,13229,13451,
     13463,13649,13763,13883,14009,14249,14303,14489,14669,14783,14831,
     15269,15569,15629,15791,15803,15923,16091,16811,16823,16883,16931,
     17183,17291,17351,17669,18131,18149,18191,18443,18731,18803,19163,
     19391,19709,19751,19889,19991,20063,20249,20369,20411,20771,20789,
     20963,21011,21089,21149,21383,21611,21803,22271,22343,22349,22409,
     22469,22751,22943,23603,23669,23909,24203,24509,24551,24611,24683,
     24749,24971,25229,25523,25643,25703,26111,26189,26849,26891,27143,
     27551,27743,27809,27983,28403,28571,28643,28751,28949,29363,29483,
     29531,29723,30269,30323,30389,30449,30671,30689,30851,30983,31151,
     31469,31649,32003,32009,32531,32771,32789,32843,33023,33191,33569,
     33623,33749,33809,34283,34631,34883,34949,35069,35111,35291,35831,
     36083,36191,36251,36383,36563,36629,36791,36923,36929,37049,37871,
     37991,38183,38189,38231,38303,38669,38723,38891,39089,39443,39551,
     39569,39971,39983,39989,40283,40343,40763,40823,40949,41231,41243,
     41603,41609,41669,41729,41969,42023,42071,42089,42131,42611,42743,
     42923,43391,43649,43691,43943,44111,44129,44189,44249,44543,44651,
     44729,44909,45131,45263,45329,45569,45971,46229,46349,46523,46589,
     46643,46691,46703,46751,47189,47363,47543,47609,48029,48131,48563,
     48731,49103,49331,49463,49811,50051,50411,50423,50591,50969,51203,
     51503,52103,52163,52289,52511,52571,52583,52631,52883,53051,53309,
     53411,53549,53591,53849,53951,54011,54251,54443,55229,55469,55631,
     55829,55889,55931,56009,56123,56489,56531,56663,56783,56891,56909,
     56951,57149,57203,57329,58049,58211,58451,58511,58889,59063,59123,
     59369,59723,60083,60149,60251,60383,60449,60509,60689,61331,61409,
     61469,61703,61751,61991,62171,62351,62423,62591,62603,63671,63743,
     63803,63863,63929,64451,64709,64763,65063,65111,65129,65171,65183,
     65309,65651,65843,65963,66029,66191,66431,66749,66791,67043,67103,
     67169,67349,67943,68111,68171,68489,68543,68669,68963,69029,69203,
     69431,69809,70589,70769,71843,71849,72269,72503,72911,73523,73589,
     73709,73751,73823,74363,74729,74771,75149,75329,75389,75503,75689,
     75983,76031,76091,76283,76871,76943,77243,77471,77543,77711,77849,
     78311,78509,78623,79151,79283,79349,79589,79769,79811,79889,80309,
     80369,80651,80669,81071,81131,81509,81563,81611,81629,81929,82223,
     82529,82763,82889,83243,83423,84011,84131,84263,84431,84443,84449,
     84503,84509,84629,85049,85103,85223,85523,85691,85829,85931,86111,
     86171,86291,86771,86843,87071,87149,87383,88463,88811,89051,89123,
     89909,90011,90089,90749,90803,90971,91463,91529,91583,91631,91691,
     92003,92243,92363,92849,92951,93323,93371,93563,93683,93911,94151,
     94229,94343,94463,95549,95723,95789,95891,96269,96443,96731,96851,
     96989,97511,97523,97829,97871,97931,97943,98123,98369,98669,98711,
     98849,98963,99023,99089,99251,99551,99623,99689,100043,100403,100811,
     101063,101411,101429,101483,101603,101789,102023,102071,102149,102551,102611,
     102911,102983,103091,103349,103391,103409,103643,104183,104231,104369,104729,
     104789,105071,105263,105503,105863,105929,105971,106103,106451,106703,107843,
     108011,108089,108131,108863,108869,108929,109211,109229,109391,109751,109883,
     110543,110609,110651,111029,111263,111323,111431,111509,111623,111731,112163,
     112289,112349,112571,112583,112643,112691,113051,113189,113783,114269,114671,
     114743,114749,115151,115163,115331,115469,115751,116243,116411,116423,116663,
     116969,117191,117269,117329,117371,117431,117503,117989,118043,118169,118571,
     118589,119363,119429,119771,119783,119849,119891,120371,120563,120671,120863,
     121403,121631,121763,121931,122231,122471,122891,123083,123269,123449,123503,
     123731,123803,123923,124529,124643,124769,124823,125003,126443,126491,126551,
     126683,126851,127103,127331,127691,127709,128483,128549,128669,128951,129011,
     129263,129443,129491,129509,129749,129971,131063,131591,131711,131783,131909,
     132263,132329,132371,132623,132851,133571,133583,133649,133709,133949,134171,
     134243,134489,134591,134609,134789,135029,135329,135449,135731,135851,136403,
     136463,136523,136751,136949,137369,137723,137771,137849,138251,138311,138389,
     138629,138923,139109,139343,139409,139511,139571,139589,139703,139883,140069,
     140111,140249,140351,140603,140663,140831,140891,141731,141803,142211,142223,
     142391,142403,142589,143243,143249,143609,144323,144383,144563,144569,144671,
     144731,144983,145091,145109,145643,145709,145823,145949,145991,146543,146603,
     146669,147011,147029,147083,147089,147503,147629,147863,148091,148331,148829,
     149111,149423,149531,149543,150011,150323,150743,150791,150989,151289,151451,
     151643,151769,151883,152063,152111,152423,153449,153509,153911,153929,154211,
     154769,155009,155231,155723,155783,156011,156371,156671,157109,157211,157271,
     157523,157889,158129,158351,158429,158663,159209,159431,159563,159629,159671,
     160031,160169,160343,161123,161303,161363,161543,161783,162209,162251,162671,
     162731,162971,163109,163469,163991,164051,164309,164831,165083,165311,165383,
     165443,165449,165983,166151,166349,166643,166823,167309,167729,168029,168071,
     168263,168449,168491,168743,168803,169283,169343,169769,169943,170003,170063,
     170609,170669,170711,170843,171023,171029,171263,171329,171449,171863,172283,
     172829,173531,173549,174143,174263,174389,174749,175211,175229,175349,175391,
     175523,175691,176303,176369,176549,176849,176903,177011,177269,177323,178289,
     178889,179051,179111,179243,179351,179429,179603,180731,180749,181523,181943,
     182111,182471,182489,182711,183191,183503,183509,183569,184511,184571,184631,
     184703,184823,184829,185051,185123,185309,185543,185651,185723,185831,185849,
     186149,186671,186689,186743,187223,187409,187469,187763,187823,187871,188291,
     188609,188729,188843,189011,189251,189389,189671,189851,189929,189989,190409,
     190523,190583,190709,190763,190829,191231,191903,192149,192191,192611,192971,
     193463,193751,193811,193871,194609,194723,194891,194963,195131,195203,195743,
     195809,195869,196043,196169,196271,196331,196643,196769,197003,197009,197369,
     197651,198323,198491,198689,199103,199109,199151,199211,200351,201011,201209,
     201251,202049,202409,202931,203249,203429,203789,204311,204329,204371,204749,
     204983,205031,205043,205391,205763,206009,206369,206483,206543,206603,207191,
     207269,207671,208511,208931,208991,209543,209789,210131,210191,210209,210803,
     210869,210923,211049,211229,211283,211643,211889,211943,212123,212909,212969,
     213203,213263,213623,213929,214283,214943,215249,215531,215723,216071,216263,
     216329,216371,216803,216851,217229,217463,217643,217823,218171,218363,218843,
     219071,219143,219311,219491,219503,219683,219731,219911,220151,220169,220403,
     220469,220589,221069,221411,221489,222023,222269,222311,222731,222791,223589,
     224069,224303,224351,224363,224429,224729,224771,224831,224891,225143,225149,
     225383,225671,225749,225983,226511,226571,226991,227189,227471,227609,227789,
     228023,228251,228311,228383,228869,228989,229283,229403,229409,229583,230063,
     230123,230189,230309,230663,231131,231431,231443,231551,232409,232709,232871,
     233069,233591,234029,234323,234683,234743,234791,234989,235043,235289,235751,
     236063,236069,236429,236609,237071,237683,237689,237791,237911,237929,238109,
     238691,238883,238949,239069,239171,240011,240209,240263,241049,241343,241589,
     241883,241931,242009,242129,242243,242603,243011,243203,243263,243623,243851,
     243863,243989,244589,244703,244943,245183,245711,245909,246329,246569,246731,
     246803,246929,247343,247391,247451,247463,247991,248063,248243,248291,248351,
     248789,249383,249563,249971,249989,250403,250643,250709,250751,250829,250889,
     251831,251969,252383,252911,253229,253343,253349,253751,253871,254249,254291,
     255023,255149,255191,255383,255743,255851,257123,257171,257189,257249,258743,
     258809,258983,259163,259271,259643,259691,259823,260009,260189,260483,260723,
     260951,261329,262049,262109,262469,262583,262649,263111,263183,263369,263429,
     263723,263849,263909,264083,264263,265091,265151,265169,265403,265511,265571,
     266369,266411,266663,267203,267551,267749,267803,267863,267929,268043,268049,
     268211,268343,268643,269063,269183,269651,269723,269891,270191,270269,271109,
     271289,271571,271703,271769,271829,272003,272183,272771,273131,273503,273551,
     273569,274271,274283,274451,274583,274751,274811,274931,275003,275531,275549,
     275669,275711,275963,276443,276449,277223,277331,277643,277691,277883,278051,
     278363,278543,278651,279143,279269,279431,280103,280223,280229,280883,281549,
     281609,281663,282389,282563,282671,283571,283631,283763,283949,284489,284723,
     284831,284969,285023,285611,286043,286103,286469,286589,286763,287789,287849,
     288089,288731,288989,289031,289343,289511,289589,289643,289889,290189,290243,
     290429,291209,291443,291491,291503,291509,291563,291569,292091,292223,293543,
     293651,293729,294251,294383,294803,294923,295049,295271,295283,295703,295871,
     295943,296183,296363,296591,297023,297623,297971,298211,298631,298691,298709,
     299063,299363,299891,299969,300491,300623,300743,301751,301949,302111,302171,
     302189,302411,302429,302843,303029,303371,303431,303983,304049,304151,304169,
     304211,304523,304751,304763,304943,305351,305369,305411,305423,305603,305771,
     306011,306191,306503,306749,307031,307091,307523,307871,308051,308663,308723,
     308849,309503,309623,309989,310049,310091,310283,310571,310889,311009,311123,
     311183,311303,311711,312023,312209,312269,312551,312971,312989,313031,313331,
     313343,313829,314063,314189,314243,314903,315011,315083,315449,315569,315743,
     316223,316469,316691,316703,317123,317171,317351,317363,317489,317711,317783,
     317969,318203,318431,318569,318749,318863,319031,319211,320009,320063,320291,
     320471,320483,321203,321311,321449,321851,322589,322709,323549,323651,323789,
     324431,324503,324689,324743,324809,324869,325163,325271,325463,325571,325751,
     325883,326171,326369,326951,327011,327023,327263,327311,327689,327923,328343,
     328829,328931,329123,329243,329471,329489,329663,329711,329891,330149,330329,
     330509,330569,331031,331283,331769,332009,332309,333071,333323,333491,333563,
     333929,334289,334349,334511,334643,334931,335171,335411,335609,335669,336029,
     336491,336989,337049,337091,337349,337871,338231,339023,339323,339389,340283,
     340583,340709,340811,341123,341303,341543,342143,342203,342869,342929,343169,
     343589,343649,343823,344111,344189,345731,345749,345791,345869,346331,346589,
     346751,346763,347129,347183,347489,347969,348443,348563,348629,348851,348989,
     349529,349931,350111,350249,350351,350789,350891,351269,351311,351563,351731,
     351749,351971,352043,352109,352403,352409,352931,352949,353471,354023,354143,
     354323,354869,354911,354983,355109,355331,355571,355643,356591,356831,356969,
     357509,357611,358031,358223,358229,358331,358769,358829,359003,359069,359129,
     359171,359231,359783,360089,360611,360749,360851,360869,360989,361409,361451,
     361643,362003,362291,362723,362903,362969,363329,363491,363911,364103,364289,
     364349,364571,364751,365069,365411,365471,365591,365903,366923,368129,368411,
     368783,369191,369269,369731,369983,370451,371249,371303,371471,371669,372269,
     372689,373049,373091,373151,373823,374009,374189,374351,374669,374771,374903,
     375029,375209,375569,375971,376511,376823,377171,377183,377231,377291,377369,
     377543,377831,378011,378083,378089,378509,378629,378671,379289,379343,379391,
     379751,379811,380309,380423,380591,380729,381323,381371,381389,381791,381911,
     382163,382229,382391,382643,382751,382769,382883,383291,383483,383891,384029,
     384383,384509,384623,385223,385289,385331,385571,385589,385811,385943,386429,
     386723,387071,387503,387683,387911,388109,388163,388691,388931,389111,389531,
     389663,389849,390191,390503,390809,391823,391889,392363,393083,393203,393209,
     394409,394811,395189,395303,395849,395891,396323,396983,397289,397751,397763,
     397829,398129,398423,399071,399131,399263,399989,400331,400391,400703,401231,
     401909,402029,402089,402371,402383,402851,403043,403289,403391,403649,403703,
     404009,404531,404951,405011,405029,405269,405689,406349,406403,406583,406649,
     406811,406883,407471,407843,407969,408389,408563,408689,408911,409163,409289,
     409709,409823,410171,411083,411371,411563,411809,412031,413009,413711,413849,
     413951,414203,414611,414731,414923,415469,415643,415823,415931,415949,416243,
     416249,416291,416963,417251,417311,417491,417509,417869,418031,418109,418331,
     418349,418751,418889,419183,419189,419231,419291,419603,419651,420149,420383,
     420551,420929,421409,421469,421691,422063,422069,422231,422249,422309,422549,
     423191,423323,423389,423749,423803,424709,424769,425123,425363,425471,425489,
     426089,426131,426311,426551,427151,427403,427529,427991,428471,428843,428951,
     429083,429449,429911,430289,430649,430823,430949,431363,431369,431891,432023,
     432149,432203,432251,432749,432923,432989,433571,433943,434009,434243,434363,
     434471,434831,434909,434963,435371,435731,436283,436343,437243,437771,438131,
     438143,438611,438671,438869,439349,439511,439583,439811,440171,440183,440549,
     440831,442691,443123,443231,443291,443489,443711,443771,443909,444029,444089,
     444131,444443,444569,444623,444863,445031,445229,445271]
  let L : ℕ := qs.foldl (fun L q : ℕ =>
    if 11 ≤ q ∧ 2*q+1 < 1024^2 ∧
       ((q ≤ 1024 ∧ q.Prime ∧ (2*q+1).Prime) ∨
         Nat.gcd (q*(2*q+1)) (Nat.factorial 1024) = 1) ∧
       10^q % (2*q+1) = 2*q ∧ 100 % (2*q+1) ≠ 1 ∧ 2*q ≤ L ∧ L % q ≠ 0 then L*q else 1) 144
  let D := Nat.lcm L (2^336 * 5^144)
  have hc : 10^110 < L ∧ 10^10440 < D ∧ D < 10^10441 ∧ 10^144 ∣ D := by
    unfold D L qs
    decide +kernel
  refine ⟨D,hc.2.1,hc.2.2.1,hc.2.2.2,?_⟩
  intro k h144 force
  have hd : L ∣ k+1 := buildLength force qs 144 h144
  obtain ⟨ht,hf,hgap⟩ := period_bound (hc.1.trans_le (Nat.le_of_dvd (Nat.succ_pos k) hd)) force
  have hcop : Nat.Coprime (2^336) (5^144) := by decide +kernel
  refine ⟨Nat.lcm_dvd hd (hcop.mul_dvd_of_dvd_of_dvd ht hf),ht,hf,?_⟩
  intro q hq h11 hqn hroot
  exact ⟨force q hq h11 hqn hroot,hgap q hq h11 hqn hroot⟩

-- The five surviving ordered pairs are split by the repeated digit.
-- A witness is a proper divisor, expressed without any list permutations.
def H1 : Prop :=
  ∀ k a b : ℕ, 10^10440 < k+1 → 144 ∣ k+1 →
    ((a = 1 ∧ b = 3) ∨ (a = 7 ∧ b ∈ ([3,9] : List ℕ))) →
    2^336 ∣ k+1 → 5^144 ∣ k+1 →
    (∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ k+1 ∧ 10^100 * (q-1) < k+1) →
    (∀ q t : ℕ, q.Prime → 11 ≤ q → q < 10^k → 0 < t → t ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod q) t →
      ((a : ZMod q) * ↑((10^(k+1)-1)/9 : ℕ))^t ≠ ((a : ZMod q) - b)^t) →
    ∃ j ≤ k, ∃ d : ℕ, 1 < d ∧ d < 10^k ∧
      a*((10^(k+1)-1)/9)+b*10^j ≡ a*10^j [MOD d]

def H2 : Prop :=
  ∀ k a b : ℕ, 10^10440 < k+1 → 144 ∣ k+1 →
    (a = 3 ∧ b ∈ ([1,7] : List ℕ)) →
    2^336 ∣ k+1 → 5^144 ∣ k+1 →
    (∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ k+1 ∧ 10^100 * (q-1) < k+1) →
    (∀ q t : ℕ, q.Prime → 11 ≤ q → q < 10^k → 0 < t → t ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod q) t →
      ((a : ZMod q) * ↑((10^(k+1)-1)/9 : ℕ))^t ≠ ((a : ZMod q) - b)^t) →
    ∃ j ≤ k, ∃ d : ℕ, 1 < d ∧ d < 10^k ∧
      a*((10^(k+1)-1)/9)+b*10^j ≡ a*10^j [MOD d]

theorem main : H1 → H2 → OMA.R_oeis_a003459_R1.H2 := by
  intro h₁ h₂ p hg hperm shape
  rcases near_repdigit_alternative hg hperm shape.1 shape.2 with done|⟨k,a,b,ha,hb,hne,pm,lo⟩
  · exact done
  have hp : ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits 10 l).Prime :=
    fun l hl => hperm l (hl.trans pm.symm)
  have hk := notSmall lo ha hb hne hp
  have ht := periodTest ha hb hne hp
  have force := forceLength hk ha hb hne ht
  have h144 := firstPeriods hk force
  have hn : 18 ∣ k+1 := dvd_trans (by decide : 18 ∣ 144) h144
  obtain ⟨hc,he⟩ := pairTest hk hn ha hb hp
  have h97 : ¬ (a = 9 ∧ b = 7) := by
    rintro ⟨rfl,rfl⟩
    exact no97 hk hn hp
  have h19 : ¬ (a = 1 ∧ b = 9) := by
    rintro ⟨rfl,rfl⟩
    exact no19 hk hn hp
  have cases : ((a = 1 ∧ b = 3) ∨ (a = 7 ∧ b ∈ ([3,9] : List ℕ))) ∨
      (a = 3 ∧ b ∈ ([1,7] : List ℕ)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb ⊢
    omega
  obtain ⟨D,hlarge,_,_,cert⟩ := period_stride
  obtain ⟨hdvd,htwo,hfive,hgap⟩ := cert k h144 force
  have hlong := hlarge.trans_le (Nat.le_of_dvd (Nat.succ_pos k) hdvd)
  have hd : ∃ j ≤ k, ∃ d : ℕ, 1 < d ∧ d < 10^k ∧
      a*((10^(k+1)-1)/9)+b*10^j ≡ a*10^j [MOD d] := by
    rcases cases with h|h
    · exact h₁ k a b hlong h144 h htwo hfive hgap ht
    · exact h₂ k a b hlong h144 h htwo hfive hgap ht
  obtain ⟨j,hj,d,hd1,hd2,hm⟩ := hd
  obtain ⟨v,hv,hl,hr⟩ := atPosition hj (digit_range ha).1 (digit_range hb).1 hp
  rw [← hr] at hm
  have hz : v ≡ 0 [MOD d] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl (a*10^j)) (by rw [zero_add]; exact hm)
  exact (Nat.not_prime_of_dvd_of_ne (Nat.modEq_zero_iff_dvd.mp hz)
    hd1.ne' (hd2.trans_le hl).ne hv).elim

end OMA.R_oeis_a003459_R1_H2_R2
