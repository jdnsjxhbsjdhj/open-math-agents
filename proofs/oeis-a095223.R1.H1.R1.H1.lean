import OMAReductions.R_oeis_a095223_R1_H1_R1

namespace OMA.P_oeis_a095223_R1_H1_R1_H1

private def powModGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModGo fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 1 then (sq * (a % m)) % m else sq

private lemma powModGo_eq : ∀ fuel a e m, e < 2 ^ fuel → powModGo fuel a e m = a ^ e % m
  | 0, _, e, _, hf => by
    have : e = 0 := by omega
    subst this; simp [powModGo]
  | fuel + 1, a, e, m, hf => by
    unfold powModGo
    split_ifs with h0 hodd
    · subst h0; simp
    · have hf' : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hf; omega
      rw [powModGo_eq fuel a (e / 2) m hf']
      have he : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he, pow_succ, pow_add]
      simp [Nat.mul_mod]
    · have hf' : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hf; omega
      rw [powModGo_eq fuel a (e / 2) m hf']
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      simp [Nat.mul_mod]

private def powMod (a e m : Nat) : Nat := powModGo 250 a e m

private def isCompFast (n : Nat) : Bool :=
  if n < 2 then true
  else if n == 2 then false
  else if n % 2 == 0 then true
  else decide (n < 2 ^ 250) && (powMod 2 (n - 1) n != 1)

private lemma not_prime_of_isCompFast {n : Nat} (h : isCompFast n = true) : ¬ n.Prime := by
  intro hp
  unfold isCompFast at h
  have hge2 : ¬ n < 2 := not_lt.mpr hp.two_le
  rw [if_neg hge2] at h
  by_cases h2 : n = 2
  · subst h2; simp at h
  · have h2b : (n == 2) = false := beq_false_of_ne h2
    rw [if_neg (by simp [h2b])] at h
    have hodd : n % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | ho
      · exact absurd rfl h2
      · exact ho
    rw [if_neg (by simp [hodd])] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨hlt250, h⟩
    rw [powMod, powModGo_eq 250 2 (n - 1) n (by omega)] at h
    have : Fact n.Prime := ⟨hp⟩
    have hcop : Nat.Coprime 2 n := by
      rw [Nat.coprime_two_left]
      exact Nat.odd_iff.mpr hodd
    have hne0 : (2 : ZMod n) ≠ 0 := by
      intro hz
      have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp hz
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hflt : (2 : ZMod n) ^ (n - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
    have hcast : ((2 ^ (n - 1) : Nat) : ZMod n) = ((1 : Nat) : ZMod n) := by
      push_cast; exact hflt
    have hmod : 2 ^ (n - 1) % n = 1 % n := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rw [Nat.mod_eq_of_lt hp.one_lt] at hmod
    exact h hmod

private inductive Cert
  | small (p : Nat)
  | pock (p : Nat) (factors : List (Nat × Nat × Nat × Cert))

private def Cert.val : Cert → Nat
  | .small p => p
  | .pock p _ => p

private def checkCert : Cert → Bool
  | .small p => decide (Nat.Prime p)
  | .pock p fs =>
    if 1 < p ∧ p < 2 ^ 250 then
      let rec go : List (Nat × Nat × Nat × Cert) → Nat → Option Nat
        | [], acc => some acc
        | (q, e, a, sub) :: rest, acc =>
          if 0 < e && sub.val == q && checkCert sub &&
             powMod a (p - 1) p == 1 &&
             (let r := powMod a ((p - 1) / q) p
              1 ≤ r && Nat.gcd (r - 1) p == 1) &&
             (let qe := q ^ e
              Nat.gcd acc qe == 1 && (p - 1) % qe == 0) then
            go rest (acc * q ^ e)
          else none
      match go fs 1 with
      | some F => p < F * F && (p - 1) % F == 0
      | none => false
    else false

private lemma pow_dvd_of_dvd_not_dvd_div {m d q e : Nat} (hq : q.Prime) (he : 0 < e)
    (hm : m ≠ 0) (hd_dvd : d ∣ m) (hqe_dvd : q ^ e ∣ m) (hnot : ¬ d ∣ m / q) :
    q ^ e ∣ d := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hd_dvd
  have hq_dvd_m : q ∣ m := dvd_trans (dvd_pow_self q (by omega)) hqe_dvd
  have hmq0 : m / q ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hq_dvd_m⟩
  rw [hq.pow_dvd_iff_le_factorization hd0]
  by_contra hlt
  push Not at hlt
  apply hnot
  rw [← Nat.factorization_le_iff_dvd hd0 hmq0]
  intro l
  have hle_m : d.factorization l ≤ m.factorization l :=
    (Nat.factorization_le_iff_dvd hd0 hm).mpr hd_dvd l
  have hmul : m / q * q = m := Nat.div_mul_cancel hq_dvd_m
  have h1 := congrArg (fun x => x.factorization l) hmul
  rw [Nat.factorization_mul hmq0 hq.ne_zero, Finsupp.add_apply, hq.factorization,
    Finsupp.single_apply] at h1
  by_cases hl : l = q
  · subst hl
    simp only [↓reduceIte] at h1
    have he_le : e ≤ m.factorization l := (hq.pow_dvd_iff_le_factorization hm).mp hqe_dvd
    omega
  · have hne : q ≠ l := fun h => hl h.symm
    simp only [hne, ↓reduceIte, add_zero] at h1
    omega

private lemma pock_step_dvd {p r q e a : Nat} (hp1 : 1 < p) (hr : r.Prime) (hrp : r ∣ p)
    (hq : q.Prime) (he : 0 < e) (hqe : q ^ e ∣ p - 1)
    (ha1 : a ^ (p - 1) % p = 1)
    (h1r : 1 ≤ a ^ ((p - 1) / q) % p)
    (hcop : Nat.gcd (a ^ ((p - 1) / q) % p - 1) p = 1) :
    q ^ e ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hmod1 : (a : ZMod r) ^ (p - 1) = 1 := by
    have h1 : ((a ^ (p - 1) % p : Nat) : ZMod r) = ((1 : Nat) : ZMod r) := by rw [ha1]
    have h2 : ((a ^ (p - 1) % p : Nat) : ZMod r) = ((a ^ (p - 1) : Nat) : ZMod r) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact (Nat.mod_modEq _ p).of_dvd hrp
    rw [h2] at h1
    simpa using h1
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro hz
    have hp1' : p - 1 ≠ 0 := by omega
    rw [hz, zero_pow hp1'] at hmod1
    exact zero_ne_one hmod1
  have hnot1 : (a : ZMod r) ^ ((p - 1) / q) ≠ 1 := by
    intro heq
    set rem := a ^ ((p - 1) / q) % p
    have hrem : (rem : ZMod r) = (1 : ZMod r) := by
      have h2 : (rem : ZMod r) = ((a ^ ((p - 1) / q) : Nat) : ZMod r) := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact (Nat.mod_modEq _ p).of_dvd hrp
      rw [h2]; simpa using heq
    have hdvd_rem : r ∣ rem - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_sub h1r, Nat.cast_one, hrem, sub_self]
    have hdvd_gcd : r ∣ Nat.gcd (rem - 1) p := Nat.dvd_gcd hdvd_rem hrp
    rw [hcop] at hdvd_gcd
    exact hr.not_dvd_one hdvd_gcd
  have hord_dvd_p : orderOf (a : ZMod r) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hmod1
  have hord_not_dvd : ¬ orderOf (a : ZMod r) ∣ (p - 1) / q := by
    intro hd
    exact hnot1 (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hqe_dvd_ord : q ^ e ∣ orderOf (a : ZMod r) :=
    pow_dvd_of_dvd_not_dvd_div hq he (by omega) hord_dvd_p hqe hord_not_dvd
  have hord_dvd_r : orderOf (a : ZMod r) ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  exact dvd_trans hqe_dvd_ord hord_dvd_r

private lemma prime_of_checkCert : ∀ c : Cert, checkCert c = true → c.val.Prime
  | .small p, h => by
    unfold checkCert at h
    exact of_decide_eq_true h
  | .pock p fs, h => by
    unfold checkCert at h
    split_ifs at h with hp1
    · rcases hp1 with ⟨hp1, hp250⟩
      suffices ∀ (l : List (Nat × Nat × Nat × Cert)) (acc F : Nat),
          (∀ x ∈ l, checkCert x.2.2.2 = true → x.2.2.2.val.Prime) →
          checkCert.go p l acc = some F →
          ∀ r : Nat, r.Prime → r ∣ p → acc ∣ r - 1 → F ∣ r - 1 by
        cases hgo : checkCert.go p fs 1 with
        | none => simp [hgo] at h
        | some F =>
          rw [hgo] at h
          dsimp only at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          have hsub : ∀ x ∈ fs, checkCert x.2.2.2 = true → x.2.2.2.val.Prime := by
            intro x hx hcx
            have _hlt : sizeOf x.2.2.2 < 1 + p + sizeOf fs := by
              have h1 := List.sizeOf_lt_of_mem hx
              rcases x with ⟨q, e, a, sub⟩
              simp only [Prod.mk.sizeOf_spec] at h1 ⊢
              omega
            exact prime_of_checkCert x.2.2.2 hcx
          have hr_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
          have hr_dvd : p.minFac ∣ p := Nat.minFac_dvd p
          have hF_dvd : F ∣ p.minFac - 1 :=
            this fs 1 F hsub hgo p.minFac hr_prime hr_dvd (one_dvd _)
          have hr_sub_pos : 0 < p.minFac - 1 := by
            have := hr_prime.two_le; omega
          have hF_lt : F < p.minFac := by
            have := Nat.le_of_dvd hr_sub_pos hF_dvd
            omega
          by_contra hnp
          have hnp' : ¬ p.Prime := hnp
          have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp'
          rw [sq] at hsq
          have : F * F < p.minFac * p.minFac := Nat.mul_lt_mul'' hF_lt hF_lt
          omega
      intro l
      induction l with
      | nil =>
        intro acc F _ hgo r _ _ hacc
        unfold checkCert.go at hgo
        simp only [Option.some.injEq] at hgo
        subst hgo
        exact hacc
      | cons head tail ih =>
        rcases head with ⟨q, e, a, sub⟩
        intro acc F hsub hgo r hr hrp hacc
        unfold checkCert.go at hgo
        split_ifs at hgo with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨he, hsubval⟩, hsubok⟩, ha1⟩, ⟨h1r, hcop⟩⟩, ⟨hcopAcc, hqe_mod⟩⟩
          have hq : q.Prime := by
            have := hsub (q, e, a, sub) (List.mem_cons_self ..) hsubok
            rwa [hsubval] at this
          have hlt1 : p - 1 < 2 ^ 250 := by omega
          have hlt2 : (p - 1) / q < 2 ^ 250 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt1
          rw [powMod, powModGo_eq 250 a (p - 1) p hlt1] at ha1
          rw [powMod, powModGo_eq 250 a ((p - 1) / q) p hlt2] at h1r hcop
          have hqe_dvd : q ^ e ∣ p - 1 := Nat.dvd_of_mod_eq_zero hqe_mod
          have hqe_r : q ^ e ∣ r - 1 :=
            pock_step_dvd hp1 hr hrp hq he hqe_dvd ha1 h1r hcop
          have hacc_mul : acc * q ^ e ∣ r - 1 :=
            (Nat.coprime_iff_gcd_eq_one.mpr hcopAcc).mul_dvd_of_dvd_of_dvd hacc hqe_r
          exact ih (acc * q ^ e) F (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hgo r hr hrp hacc_mul

private def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let p := fibPair n
    (p.2, p.1 + p.2)

private lemma fibPair_eq (n : Nat) : fibPair n = (Nat.fib n, Nat.fib (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fibPair, ih]
    exact Prod.ext rfl (Nat.fib_add_two.symm)

private def fibFast (n : Nat) : Nat := (fibPair n).1

private lemma fibFast_eq (n : Nat) : fibFast n = Nat.fib n := by
  simp [fibFast, fibPair_eq]

private def allCompBetween (a lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun off =>
    isCompFast (fibFast (lo + off) - fibFast a)

private lemma not_prime_of_allCompBetween {a lo hi : Nat} (h : allCompBetween a lo hi = true) :
    ∀ k, lo ≤ k → k < hi → ¬ (Nat.fib k - Nat.fib a).Prime := by
  intro k hlo hhi
  unfold allCompBetween at h
  rw [List.all_eq_true] at h
  have hmem : k - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
  have hc := h (k - lo) hmem
  have hadd : lo + (k - lo) = k := by omega
  rw [hadd, fibFast_eq, fibFast_eq] at hc
  exact not_prime_of_isCompFast hc

private def step (x y : Nat) : Prop :=
  IsLeast {F : Nat | (∃ k, Nat.fib k = F) ∧ (F - x).Prime} y

private lemma step_gt {x y : Nat} (h : step x y) : x < y := by
  have hp : (y - x).Prime := h.1.2
  have := hp.two_le
  omega

private lemma step_unique {x y₁ y₂ : Nat} (h1 : step x y₁) (h2 : step x y₂) : y₁ = y₂ :=
  le_antisymm (h1.2 h2.1) (h2.2 h1.1)

private lemma fib_strictMono_ge2 {a b : Nat} (ha : 2 ≤ a) (hab : a < b) :
    Nat.fib a < Nat.fib b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact Nat.fib_lt_fib_succ ha
    · exact lt_trans (ih hlt) (Nat.fib_lt_fib_succ (by omega))

private lemma fib_le_of_le {a b : Nat} (hab : a ≤ b) : Nat.fib a ≤ Nat.fib b :=
  Nat.fib_mono hab

private lemma fib_inj_ge2 {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Nat.fib a = Nat.fib b) :
    a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (ne_of_lt (fib_strictMono_ge2 ha hlt))
  · exact heq
  · exact absurd h.symm (ne_of_lt (fib_strictMono_ge2 hb hgt))

private lemma step_of_range {a b : Nat}
    (hp : (Nat.fib b - Nat.fib a).Prime)
    (hcomp : ∀ k, a + 1 ≤ k → k < b → ¬ (Nat.fib k - Nat.fib a).Prime) :
    step (Nat.fib a) (Nat.fib b) := by
  refine ⟨⟨⟨b, rfl⟩, hp⟩, ?_⟩
  rintro F ⟨⟨k, rfl⟩, hk⟩
  by_contra hlt
  push Not at hlt
  have hka : Nat.fib a < Nat.fib k := by
    have := hk.two_le; omega
  have hlt_k : a < k := by
    by_contra hle; push Not at hle
    exact not_lt.mpr (fib_le_of_le hle) hka
  have hkb : k < b := by
    by_contra hle; push Not at hle
    exact not_lt.mpr (fib_le_of_le hle) hlt
  exact hcomp k (by omega) hkb hk

private def cert_36_25 : Cert := Cert.pock 14855327 [(7427663, 1, 2, Cert.pock 7427663 [(10891, 1, 2, Cert.pock 10891 [(11, 2, 2, Cert.small 11)])])]
private def cert_49_36 : Cert := Cert.pock 7763811697 [(70111, 1, 2, Cert.pock 70111 [(41, 1, 2, Cert.small 41), (19, 1, 2, Cert.small 19)]), (769, 1, 2, Cert.small 769)]
private def cert_180_49 : Cert := Cert.pock 18547707689471986212190138513620965711 [(88184065169146226689917197593, 1, 2, Cert.pock 88184065169146226689917197593 [(129636621409, 1, 2, Cert.pock 129636621409 [(192911639, 1, 2, Cert.pock 192911639 [(12113, 1, 2, Cert.pock 12113 [(757, 1, 2, Cert.small 757)]), (7963, 1, 2, Cert.pock 7963 [(1327, 1, 2, Cert.small 1327)])])]), (9987931, 1, 2, Cert.pock 9987931 [(110977, 1, 2, Cert.pock 110977 [(17, 2, 2, Cert.small 17), (2, 7, 5, Cert.small 2)])])])]
private def cert_211_180 : Cert := Cert.pock 55835054747592776064641874395648150957526629 [(3309809014010967324463646809883, 1, 2, Cert.pock 3309809014010967324463646809883 [(1593121229961649, 1, 2, Cert.pock 1593121229961649 [(1265201297, 1, 2, Cert.pock 1265201297 [(3438047, 1, 2, Cert.pock 3438047 [(101119, 1, 2, Cert.pock 101119 [(887, 1, 2, Cert.small 887)])])])]), (147073662443, 1, 2, Cert.pock 147073662443 [(507329, 1, 2, Cert.pock 507329 [(7927, 1, 2, Cert.pock 7927 [(1321, 1, 2, Cert.small 1321)])])])])]
private def cert_325_276 : Cert := Cert.pock 37281903590457496508285863265309597371022558772956483359856310315593 [(65380237500626931684447493766238298396130976116662136393356231, 1, 2, Cert.pock 65380237500626931684447493766238298396130976116662136393356231 [(6940873106131487721794912784891536605920367, 1, 2, Cert.pock 6940873106131487721794912784891536605920367 [(1060349565233931434396571281, 1, 2, Cert.pock 1060349565233931434396571281 [(12923969957, 1, 2, Cert.pock 12923969957 [(272267, 1, 2, Cert.pock 272267 [(136133, 1, 2, Cert.pock 136133 [(34033, 1, 2, Cert.pock 34033 [(709, 1, 2, Cert.small 709)])])])]), (37699, 1, 2, Cert.pock 37699 [(103, 1, 2, Cert.small 103), (61, 1, 2, Cert.small 61)])])])])]

set_option maxRecDepth 16384 in
private lemma prime_36_25 : (Nat.fib 36 - Nat.fib 25).Prime := by
  have hval : cert_36_25.val = Nat.fib 36 - Nat.fib 25 := by
    rw [← fibFast_eq 36, ← fibFast_eq 25]; decide
  rw [← hval]
  exact prime_of_checkCert cert_36_25 (by decide)

set_option maxRecDepth 16384 in
private lemma prime_49_36 : (Nat.fib 49 - Nat.fib 36).Prime := by
  have hval : cert_49_36.val = Nat.fib 49 - Nat.fib 36 := by
    rw [← fibFast_eq 49, ← fibFast_eq 36]; decide
  rw [← hval]
  exact prime_of_checkCert cert_49_36 (by decide)

set_option maxRecDepth 16384 in
private lemma prime_180_49 : (Nat.fib 180 - Nat.fib 49).Prime := by
  have hval : cert_180_49.val = Nat.fib 180 - Nat.fib 49 := by
    rw [← fibFast_eq 180, ← fibFast_eq 49]; decide
  rw [← hval]
  exact prime_of_checkCert cert_180_49 (by decide)

set_option maxRecDepth 16384 in
private lemma prime_211_180 : (Nat.fib 211 - Nat.fib 180).Prime := by
  have hval : cert_211_180.val = Nat.fib 211 - Nat.fib 180 := by
    rw [← fibFast_eq 211, ← fibFast_eq 180]; decide
  rw [← hval]
  exact prime_of_checkCert cert_211_180 (by decide)

set_option maxRecDepth 16384 in
private lemma prime_325_276 : (Nat.fib 325 - Nat.fib 276).Prime := by
  have hval : cert_325_276.val = Nat.fib 325 - Nat.fib 276 := by
    rw [← fibFast_eq 325, ← fibFast_eq 276]; decide
  rw [← hval]
  exact prime_of_checkCert cert_325_276 (by decide)

private lemma small_prime {a b : Nat} (h : decide (Nat.Prime (fibFast b - fibFast a)) = true) :
    (Nat.fib b - Nat.fib a).Prime := by
  rw [← fibFast_eq b, ← fibFast_eq a]
  exact of_decide_eq_true h

private lemma step_1_4 : step (Nat.fib 1) (Nat.fib 4) :=
  step_of_range (small_prime (by decide))
    (not_prime_of_allCompBetween (by decide))
private lemma step_4_5 : step (Nat.fib 4) (Nat.fib 5) :=
  step_of_range (small_prime (by decide))
    (not_prime_of_allCompBetween (by decide))
private lemma step_5_6 : step (Nat.fib 5) (Nat.fib 6) :=
  step_of_range (small_prime (by decide))
    (not_prime_of_allCompBetween (by decide))
private lemma step_6_7 : step (Nat.fib 6) (Nat.fib 7) :=
  step_of_range (small_prime (by decide))
    (not_prime_of_allCompBetween (by decide))
set_option maxRecDepth 16384 in
private lemma step_7_12 : step (Nat.fib 7) (Nat.fib 12) :=
  step_of_range (small_prime (by decide))
    (not_prime_of_allCompBetween (by decide))
set_option maxRecDepth 16384 in
private lemma step_12_13 : step (Nat.fib 12) (Nat.fib 13) :=
  step_of_range (small_prime (by decide))
    (not_prime_of_allCompBetween (by decide))
set_option maxRecDepth 16384 in
private lemma step_13_18 : step (Nat.fib 13) (Nat.fib 18) :=
  step_of_range (small_prime (by decide))
    (not_prime_of_allCompBetween (by decide))
set_option maxRecDepth 16384 in
private lemma step_18_19 : step (Nat.fib 18) (Nat.fib 19) :=
  step_of_range (small_prime (by decide))
    (not_prime_of_allCompBetween (by decide))
private def cert_24_19 : Cert := Cert.pock 42187 [(89, 1, 2, Cert.small 89), (79, 1, 2, Cert.small 79)]
private def cert_25_24 : Cert := Cert.pock 28657 [(199, 1, 2, Cert.small 199)]

set_option maxRecDepth 8192 in
private lemma prime_24_19 : (Nat.fib 24 - Nat.fib 19).Prime := by
  have hval : cert_24_19.val = Nat.fib 24 - Nat.fib 19 := by
    rw [← fibFast_eq 24, ← fibFast_eq 19]; decide
  rw [← hval]
  exact prime_of_checkCert cert_24_19 (by decide)

set_option maxRecDepth 8192 in
private lemma prime_25_24 : (Nat.fib 25 - Nat.fib 24).Prime := by
  have hval : cert_25_24.val = Nat.fib 25 - Nat.fib 24 := by
    rw [← fibFast_eq 25, ← fibFast_eq 24]; decide
  rw [← hval]
  exact prime_of_checkCert cert_25_24 (by decide)

set_option maxRecDepth 8192 in
private lemma step_19_24 : step (Nat.fib 19) (Nat.fib 24) :=
  step_of_range prime_24_19
    (not_prime_of_allCompBetween (by decide))
set_option maxRecDepth 8192 in
private lemma step_24_25 : step (Nat.fib 24) (Nat.fib 25) :=
  step_of_range prime_25_24
    (not_prime_of_allCompBetween (by decide))
set_option maxRecDepth 16384 in
private lemma step_25_36 : step (Nat.fib 25) (Nat.fib 36) :=
  step_of_range prime_36_25
    (not_prime_of_allCompBetween (by decide))
set_option maxRecDepth 16384 in
private lemma step_36_49 : step (Nat.fib 36) (Nat.fib 49) :=
  step_of_range prime_49_36
    (not_prime_of_allCompBetween (by decide))
set_option maxRecDepth 16384 in
private lemma step_49_180 : step (Nat.fib 49) (Nat.fib 180) :=
  step_of_range prime_180_49
    (not_prime_of_allCompBetween (by decide))
set_option maxRecDepth 16384 in
private lemma step_180_211 : step (Nat.fib 180) (Nat.fib 211) :=
  step_of_range prime_211_180
    (not_prime_of_allCompBetween (by decide))

set_option maxRecDepth 16384 in
private lemma step_from_211 {y : Nat} (h : step (Nat.fib 211) y) :
    y = Nat.fib 276 ∨ Nat.fib 307 < y := by
  rcases h.1 with ⟨⟨k, rfl⟩, hk⟩
  by_cases hle : k ≤ 307
  · left
    have hgt : 211 < k := by
      by_contra h1; push Not at h1
      have := fib_le_of_le h1
      have := hk.two_le; omega
    by_cases h276 : k = 276
    · subst h276; rfl
    · exfalso
      rcases lt_or_gt_of_ne h276 with hlt | hgt2
      · exact not_prime_of_allCompBetween (a := 211) (lo := 212) (hi := 276) (by decide) k (by omega) hlt hk
      · exact not_prime_of_allCompBetween (a := 211) (lo := 277) (hi := 308) (by decide) k (by omega) (by omega) hk
  · right
    exact fib_strictMono_ge2 (by omega) (by omega)

set_option maxRecDepth 16384 in
private lemma step_from_276 {y : Nat} (h : step (Nat.fib 276) y) :
    Nat.fib 307 < y := by
  rcases h.1 with ⟨⟨k, rfl⟩, hk⟩
  by_cases hle : k ≤ 307
  · exfalso
    have hgt : 276 < k := by
      by_contra h1; push Not at h1
      have := fib_le_of_le h1
      have := hk.two_le; omega
    exact not_prime_of_allCompBetween (a := 276) (lo := 277) (hi := 308) (by decide) k (by omega) (by omega) hk
  · exact fib_strictMono_ge2 (by omega) (by omega)

private lemma rtg_gt {x y : Nat} (h : Relation.ReflTransGen step x y) : x ≤ y := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih => exact le_trans ih (le_of_lt (step_gt hstep))

private lemma reachable_le_307 {y : Nat} (hr : Relation.ReflTransGen step 1 y)
    (hle : y ≤ Nat.fib 307) :
    y ∈ [1, 4, 5, 6, 7, 12, 13, 18, 19, 24, 25, 36, 49, 180, 211, 276].map Nat.fib := by
  have hwalk : ∀ {a b : Nat}, step (Nat.fib a) (Nat.fib b) →
      Relation.ReflTransGen step (Nat.fib a) y →
      y = Nat.fib a ∨ Relation.ReflTransGen step (Nat.fib b) y := by
    intro a b hab hrt
    cases hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | head hstep hrest _ =>
      rw [step_unique hstep hab] at hrest
      exact Or.inr hrest
  change Relation.ReflTransGen step (Nat.fib 1) y at hr
  rcases hwalk step_1_4 hr with rfl | hr; · simp
  rcases hwalk step_4_5 hr with rfl | hr; · simp
  rcases hwalk step_5_6 hr with rfl | hr; · simp
  rcases hwalk step_6_7 hr with rfl | hr; · simp
  rcases hwalk step_7_12 hr with rfl | hr; · simp
  rcases hwalk step_12_13 hr with rfl | hr; · simp
  rcases hwalk step_13_18 hr with rfl | hr; · simp
  rcases hwalk step_18_19 hr with rfl | hr; · simp
  rcases hwalk step_19_24 hr with rfl | hr; · simp
  rcases hwalk step_24_25 hr with rfl | hr; · simp
  rcases hwalk step_25_36 hr with rfl | hr; · simp
  rcases hwalk step_36_49 hr with rfl | hr; · simp
  rcases hwalk step_49_180 hr with rfl | hr; · simp
  rcases hwalk step_180_211 hr with rfl | hr; · simp
  cases hr using Relation.ReflTransGen.head_induction_on with
  | refl => simp
  | head hstep hrest _ =>
    rcases step_from_211 hstep with rfl | hgt
    · cases hrest using Relation.ReflTransGen.head_induction_on with
      | refl => simp
      | head hstep2 hrest2 _ =>
        have h1 := step_from_276 hstep2
        have h2 := rtg_gt hrest2
        omega
    · have h2 := rtg_gt hrest
      omega

theorem main_aux : OMA.R_oeis_a095223_R1_H1_R1.H1 := by
  intro i hi7 hi307 h3 hr hno124
  have hmem := reachable_le_307 hr (fib_le_of_le hi307)
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨c, hc, hfib⟩
  have hic : i = c := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : Nat.fib 2 < Nat.fib i := fib_strictMono_ge2 (by omega) (by omega)
      simp at hfib this; omega
    all_goals exact (fib_inj_ge2 (by omega) (by omega) hfib).symm
  subst hic
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd step_12_13.1.2 (hno124 1 (by simp))
  · omega
  · exact absurd step_18_19.1.2 (hno124 1 (by simp))
  · omega
  · exact absurd step_24_25.1.2 (hno124 1 (by simp))
  · omega
  · exact ⟨49, by omega, by omega, by omega, by decide, prime_49_36⟩
  · omega
  · exact ⟨211, by omega, by omega, by omega, by decide, prime_211_180⟩
  · omega
  · exact ⟨325, by omega, by omega, by omega, by decide, prime_325_276⟩

end OMA.P_oeis_a095223_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a095223_R1_H1_R1.H1 :=
  OMA.P_oeis_a095223_R1_H1_R1_H1.main_aux
