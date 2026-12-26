import OMAReductions.R_oeis_a321610_R1_H2_R1_H1_R1

/-!
Constructive proof of `OMA.R_oeis_a321610_R1_H2_R1_H1_R1.H1`: for every `m` with
`11 ≤ m ≤ 311`, there is a bijection `f : Fin m ≃ Fin m` such that
`(2 * i + 1)^2 + (2 * i + 1) * (2 * f i + 2) + (2 * f i + 2)^2` is prime for every `i`.

Starting from a base matching for `m = 11`, each step `k → k + 1` extends the
matching by an augmenting cycle of length at most 2 (at most 2 existing vertices
moved). Chunk boundaries every 25 steps store depth-9 binary-tree snapshots of
the permutation and its inverse so every kernel check stays well below the
default recursion limit. Primality of `a^2 + a * b + b^2 < 1061^2` is certified
by coprimality with the product of odd primes below 1061.
-/

namespace OMA.S_oeis_a321610.H2H1H1Proof

/-- Product of all odd primes `< 33` (`3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31`). -/
private def mSmall : ℕ := 100280245065

/-- Product of all 176 odd primes `< 1061`. -/
private def mBig : ℕ :=
  12707650690045170517688885586130104033017124086232674179859640122242178969391740163295335149803453120190708951200759085133835956154829459940007803246310769204541633665630620949740746225846435464691982583575623969695305581290337973272667611236263511734828139619513080411912086553618015500901300630523520075143072551892738796464274257818259069414843024653450273830345415260672279468415862687829395248383728990527296520674163777690405491522908795

private lemma small_prime_dvd_mSmall :
    ∀ q : ℕ, q < 33 → 2 < q → Nat.Prime q → q ∣ mSmall := by
  intro q hlt hgt hq
  interval_cases q <;> first | exact Nat.dvd_of_mod_eq_zero (by decide) | (exfalso; revert hq; decide)

private lemma prime_of_gcd_mSmall {p : ℕ} (hlo : 33 ≤ p) (hhi : p < 1061)
    (hodd : p % 2 = 1) (hg : Nat.gcd p mSmall = 1) : Nat.Prime p := by
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hmin_p : Nat.Prime p.minFac := Nat.minFac_prime hp1
  have hmin_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt33 : p.minFac < 33 := by nlinarith
  have hne2 : p.minFac ≠ 2 := by
    intro h2
    have : 2 ∣ p := h2 ▸ hmin_dvd
    omega
  have hgt2 : 2 < p.minFac := by have := hmin_p.two_le; omega
  have hdvd_m : p.minFac ∣ mSmall := small_prime_dvd_mSmall p.minFac hlt33 hgt2 hmin_p
  have hdvd_g : p.minFac ∣ Nat.gcd p mSmall := Nat.dvd_gcd hmin_dvd hdvd_m
  rw [hg] at hdvd_g
  exact hmin_p.not_dvd_one hdvd_g

private def checkPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f =>
      let h := 1 <<< d
      checkPow2 d lo f && checkPow2 d (lo + h) f

private lemma checkPow2_spec : ∀ (d lo : ℕ) (f : ℕ → Bool),
    checkPow2 d lo f = true → ∀ x : ℕ, lo ≤ x → x < lo + (1 <<< d) → f x = true
  | 0, lo, f, h, x, h1, h2 => by
      have : x = lo := by omega
      subst this
      exact h
  | d + 1, lo, f, h, x, h1, h2 => by
      simp only [checkPow2, Bool.and_eq_true] at h
      have hpow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ]; omega
      by_cases hlt : x < lo + (1 <<< d)
      · exact checkPow2_spec d lo f h.1 x h1 hlt
      · exact checkPow2_spec d (lo + (1 <<< d)) f h.2 x (by omega) (by omega)

private lemma checkDiv_ok :
    checkPow2 9 0 (fun j =>
      !(j < 514) || !(Nat.gcd (33 + 2 * j) mSmall == 1) || mBig % (33 + 2 * j) == 0) = true := by
  decide

private lemma checkDiv_ok2 :
    checkPow2 2 512 (fun j =>
      !(j < 514) || !(Nat.gcd (33 + 2 * j) mSmall == 1) || mBig % (33 + 2 * j) == 0) = true := by
  decide

private lemma dvd_mBig_of_gcd_mSmall {j : ℕ} (hj : j < 514)
    (hg : Nat.gcd (33 + 2 * j) mSmall = 1) : (33 + 2 * j) ∣ mBig := by
  have h : (!(j < 514) || !(Nat.gcd (33 + 2 * j) mSmall == 1) || mBig % (33 + 2 * j) == 0) = true := by
    by_cases h512 : j < 512
    · exact checkPow2_spec 9 0 _ checkDiv_ok j (Nat.zero_le j) (by omega)
    · exact checkPow2_spec 2 512 _ checkDiv_ok2 j (by omega) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne, beq_iff_eq] at h
  rcases h with (h1 | h2) | h3
  · exact absurd hj h1
  · exact absurd hg h2
  · exact Nat.dvd_of_mod_eq_zero h3

private lemma prime_dvd_mSmall_lt {r : ℕ} (hr : Nat.Prime r) (hd : r ∣ mSmall) : r < 33 := by
  have hd' : r ∣ 3 * (5 * (7 * (11 * (13 * (17 * (19 * (23 * (29 * (31))))))))) := by
    change r ∣ 100280245065 at hd
    exact hd
  rcases hr.dvd_mul.mp hd' with h | hd'
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  rcases hr.dvd_mul.mp hd' with h | hd'
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  rcases hr.dvd_mul.mp hd' with h | hd'
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  rcases hr.dvd_mul.mp hd' with h | hd'
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  rcases hr.dvd_mul.mp hd' with h | hd'
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  rcases hr.dvd_mul.mp hd' with h | hd'
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  rcases hr.dvd_mul.mp hd' with h | hd'
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  rcases hr.dvd_mul.mp hd' with h | hd'
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  rcases hr.dvd_mul.mp hd' with h | hd'
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd') (by omega)

private lemma prime_dvd_mBig :
    ∀ q : ℕ, q < 1061 → 2 < q → Nat.Prime q → q ∣ mBig := by
  intro q hlt hgt hq
  by_cases h33 : q < 33
  · exact dvd_trans (small_prime_dvd_mSmall q h33 hgt hq)
      (Nat.dvd_of_mod_eq_zero (by decide : mBig % mSmall = 0))
  · have hg : Nat.gcd q mSmall = 1 := by
      by_contra hne
      have hdq : Nat.gcd q mSmall ∣ q := Nat.gcd_dvd_left q mSmall
      have hdm : Nat.gcd q mSmall ∣ mSmall := Nat.gcd_dvd_right q mSmall
      have heq : Nat.gcd q mSmall = q :=
        (hq.eq_one_or_self_of_dvd _ hdq).resolve_left hne
      rw [heq] at hdm
      exact h33 (prime_dvd_mSmall_lt hq hdm)
    have hodd : q % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exfalso
        have hd : 2 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have := (hq.eq_one_or_self_of_dvd 2 hd).resolve_left (by omega)
        omega
      · exact h1
    let j := (q - 33) / 2
    have hqj : q = 33 + 2 * j := by omega
    have hj_lt : j < 514 := by omega
    rw [hqj]
    exact dvd_mBig_of_gcd_mSmall hj_lt (hqj ▸ hg)

private lemma prime_of_gcd_mBig {p : ℕ} (hlo : 1061 ≤ p) (hhi : p < 1125721)
    (hodd : p % 2 = 1) (hg : Nat.gcd p mBig = 1) : Nat.Prime p := by
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hmin_p : Nat.Prime p.minFac := Nat.minFac_prime hp1
  have hmin_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt1061 : p.minFac < 1061 := by nlinarith
  have hne2 : p.minFac ≠ 2 := by
    intro h2
    have : 2 ∣ p := h2 ▸ hmin_dvd
    omega
  have hgt2 : 2 < p.minFac := by have := hmin_p.two_le; omega
  have hdvd_m : p.minFac ∣ mBig := prime_dvd_mBig p.minFac hlt1061 hgt2 hmin_p
  have hdvd_g : p.minFac ∣ Nat.gcd p mBig := Nat.dvd_gcd hmin_dvd hdvd_m
  rw [hg] at hdvd_g
  exact hmin_p.not_dvd_one hdvd_g

private def isPrimeQuad (a b : ℕ) : Bool :=
  let p := a * a + a * b + b * b
  if p < 33 then
    p == 7 || p == 13 || p == 19 || p == 31
  else if p < 1061 then
    Nat.gcd p mSmall == 1
  else
    p < 1125721 && Nat.gcd p mBig == 1

private lemma prime_of_isPrimeQuad (a b : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 0)
    (h : isPrimeQuad a b = true) : Nat.Prime (a ^ 2 + a * b + b ^ 2) := by
  rw [Nat.pow_two, Nat.pow_two]
  set p := a * a + a * b + b * b
  have hodd : p % 2 = 1 := by
    have h1 : a * a % 2 = 1 := by rw [Nat.mul_mod, ha]
    have h2 : a * b % 2 = 0 := by rw [Nat.mul_mod, hb]; simp
    have h3 : b * b % 2 = 0 := by rw [Nat.mul_mod, hb]
    omega
  unfold isPrimeQuad at h
  dsimp only at h
  split_ifs at h with h33 h1061
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((hp | hp) | hp) | hp
    · rw [show p = 7 from hp]; decide
    · rw [show p = 13 from hp]; decide
    · rw [show p = 19 from hp]; decide
    · rw [show p = 31 from hp]; decide
  · exact prime_of_gcd_mSmall (by omega) h1061 hodd (beq_iff_eq.mp h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact prime_of_gcd_mBig (by omega) h.1 hodd h.2

/-- Balanced binary tree representing a map `ℕ → ℕ` equal to identity outside `[0, 2^d)`. -/
private inductive BTree
  | E
  | L (v : ℕ)
  | N (l r : BTree)

open BTree in
private def BTree.get? : ℕ → BTree → ℕ → Option ℕ
  | _, E, _ => none
  | 0, L v, 0 => some v
  | d + 1, N l r, i =>
      let h := 1 <<< d
      if i < h then l.get? d i else r.get? d (i - h)
  | _, _, _ => none

private def BTree.get (d : ℕ) (t : BTree) (i : ℕ) : ℕ :=
  (t.get? d i).getD i

private lemma btree_get_ge_512 (t : BTree) : ∀ x : ℕ, 512 ≤ x → t.get 9 x = x := by
  intro x hx
  have aux : ∀ d (u : BTree) i, 1 <<< d ≤ i → u.get? d i = none := by
    intro d
    induction d with
    | zero =>
        intro u i hi
        cases u with
        | E => rfl
        | L v => cases i with | zero => omega | succ n => rfl
        | N l r => rfl
    | succ d ih =>
        intro u i hi
        cases u with
        | E => rfl
        | L v => rfl
        | N l r =>
            have hpow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
              rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ]; omega
            simp only [BTree.get?]
            rw [if_neg (by omega)]
            exact ih r (i - (1 <<< d)) (by omega)
  simp [BTree.get, aux 9 t x hx]

private structure PermOk (k : ℕ) (tf ti : BTree) : Prop where
  invL : ∀ x : ℕ, ti.get 9 (tf.get 9 x) = x
  invR : ∀ x : ℕ, tf.get 9 (ti.get 9 x) = x
  fix : ∀ x : ℕ, k ≤ x → tf.get 9 x = x

private lemma permOk_of_checks {k : ℕ} {tf ti : BTree}
    (hL : checkPow2 9 0 (fun x => ti.get 9 (tf.get 9 x) == x) = true)
    (hR : checkPow2 9 0 (fun x => tf.get 9 (ti.get 9 x) == x) = true)
    (hF : checkPow2 9 0 (fun x => x < k || tf.get 9 x == x) = true) :
    PermOk k tf ti := by
  have hL_all : ∀ x : ℕ, ti.get 9 (tf.get 9 x) = x := by
    intro x
    by_cases hlt : x < 512
    · exact beq_iff_eq.mp (checkPow2_spec 9 0 _ hL x (Nat.zero_le x) hlt)
    · rw [btree_get_ge_512 tf x (by omega), btree_get_ge_512 ti x (by omega)]
  have hR_all : ∀ x : ℕ, tf.get 9 (ti.get 9 x) = x := by
    intro x
    by_cases hlt : x < 512
    · exact beq_iff_eq.mp (checkPow2_spec 9 0 _ hR x (Nat.zero_le x) hlt)
    · rw [btree_get_ge_512 ti x (by omega), btree_get_ge_512 tf x (by omega)]
  have hfix : ∀ x : ℕ, k ≤ x → tf.get 9 x = x := by
    intro x hx
    by_cases hlt : x < 512
    · have := checkPow2_spec 9 0 _ hF x (Nat.zero_le x) hlt
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact this.resolve_left (by omega)
    · exact btree_get_ge_512 tf x (by omega)
  exact ⟨hL_all, hR_all, hfix⟩

private def PermOk.toEquiv {k : ℕ} {tf ti : BTree} (h : PermOk k tf ti) : Equiv.Perm ℕ where
  toFun := tf.get 9
  invFun := ti.get 9
  left_inv := h.invL
  right_inv := h.invR

private lemma primes_of_check {f : ℕ → ℕ}
    (hc : checkPow2 9 0 (fun x => !(x < 11) || isPrimeQuad (2 * x + 1) (2 * f x + 2)) = true) :
    ∀ i : ℕ, i < 11 →
      Nat.Prime ((2 * i + 1) ^ 2 + (2 * i + 1) * (2 * f i + 2) + (2 * f i + 2) ^ 2) := by
  intro i hi
  have := checkPow2_spec 9 0 _ hc i (Nat.zero_le i) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact prime_of_isPrimeQuad _ _ (by omega) (by omega) (this.resolve_left (not_not.mpr hi))

/-- Compact augmenting-cycle specification (0, 1, or 2 internal vertices). -/
private inductive StepData
  | s0
  | s1 (u1 : ℕ)
  | s2 (u1 u2 : ℕ)

/-- Transpositions stored in execution order (head applied first). -/
private def stepPairsRev (u0 : ℕ) : StepData → List (ℕ × ℕ)
  | .s0 => []
  | .s1 u1 => [(u0, u1)]
  | .s2 u1 u2 => [(u1, u2), (u0, u1)]

private def applySwap (a b x : ℕ) : ℕ :=
  if x = a then b else if x = b then a else x

private def applyPairsRev : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (a, b) :: rest, x => applyPairsRev rest (applySwap a b x)

private def pairsEquivRev : List (ℕ × ℕ) → Equiv.Perm ℕ
  | [] => Equiv.refl ℕ
  | (a, b) :: rest => (Equiv.swap a b).trans (pairsEquivRev rest)

private lemma pairsEquivRev_apply : ∀ (ps : List (ℕ × ℕ)) (x : ℕ),
    pairsEquivRev ps x = applyPairsRev ps x
  | [], _ => rfl
  | (a, b) :: rest, x => by
      simp [pairsEquivRev, applyPairsRev, applySwap, Equiv.trans_apply, Equiv.swap_apply_def,
        pairsEquivRev_apply rest]

private lemma applyPairsRev_append (p1 p2 : List (ℕ × ℕ)) (x : ℕ) :
    applyPairsRev (p1 ++ p2) x = applyPairsRev p2 (applyPairsRev p1 x) := by
  induction p1 generalizing x with
  | nil => rfl
  | cons p rest ih => simp [applyPairsRev, ih]

private lemma applyPairsRev_eq_self_of_not_mem {ps : List (ℕ × ℕ)} {x : ℕ}
    (h : ∀ p ∈ ps, x ≠ p.1 ∧ x ≠ p.2) : applyPairsRev ps x = x := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      have hp := h p (by simp)
      have hswap : applySwap p.1 p.2 x = x := by simp [applySwap, hp.1, hp.2]
      simp [applyPairsRev, hswap]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

private lemma applyPairsRev_step_s0 (u0 x : ℕ) :
    applyPairsRev (stepPairsRev u0 .s0) x = x := rfl

private lemma applyPairsRev_step_s1 (u0 u1 x : ℕ) :
    applyPairsRev (stepPairsRev u0 (.s1 u1)) x =
      if x = u0 then u1 else if x = u1 then u0 else x := rfl

private lemma applyPairsRev_step_s2 (u0 u1 u2 x : ℕ)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h12 : u1 ≠ u2) :
    applyPairsRev (stepPairsRev u0 (.s2 u1 u2)) x =
      if x = u0 then u1 else if x = u1 then u2 else if x = u2 then u0 else x := by
  simp only [stepPairsRev, applyPairsRev, applySwap]
  split_ifs <;> omega

private structure GoodState (k : ℕ) (tf ti : BTree) (ps : List (ℕ × ℕ)) : Prop where
  base : PermOk k tf ti
  mem : ∀ p ∈ ps, p.1 < k ∧ p.2 < k
  primes : ∀ i : ℕ, i < k →
    let a := 2 * i + 1
    let b := 2 * tf.get 9 (applyPairsRev ps i) + 2
    Nat.Prime (a ^ 2 + a * b + b ^ 2)

private lemma goodState_transfer {k : ℕ} {tf ti tf0 ti0 : BTree} {ps : List (ℕ × ℕ)}
    (hk512 : k ≤ 512) (hp : PermOk k tf ti)
    (heq : checkPow2 9 0 (fun x => tf.get 9 x == tf0.get 9 (applyPairsRev ps x)) = true)
    (hs : GoodState k tf0 ti0 ps) :
    GoodState k tf ti [] := by
  refine ⟨hp, by simp, fun i hi => ?_⟩
  have hlt512 : i < 512 := lt_of_lt_of_le hi hk512
  have hval := beq_iff_eq.mp (checkPow2_spec 9 0 _ heq i (Nat.zero_le i) hlt512)
  change Nat.Prime ((2 * i + 1) ^ 2 + (2 * i + 1) * (2 * tf.get 9 i + 2) + (2 * tf.get 9 i + 2) ^ 2)
  rw [hval]
  exact hs.primes i hi

private def checkStep (base : ℕ → ℕ) (ps : List (ℕ × ℕ)) (k : ℕ) (s : StepData) : Bool :=
  let eval := fun x => base (applyPairsRev ps x)
  match s with
  | .s0 => isPrimeQuad (2 * k + 1) (2 * k + 2)
  | .s1 u1 =>
      u1 < k &&
      isPrimeQuad (2 * k + 1) (2 * eval u1 + 2) &&
      isPrimeQuad (2 * u1 + 1) (2 * k + 2)
  | .s2 u1 u2 =>
      u1 < k && u2 < k && u1 != u2 &&
      isPrimeQuad (2 * k + 1) (2 * eval u1 + 2) &&
      isPrimeQuad (2 * u1 + 1) (2 * eval u2 + 2) &&
      isPrimeQuad (2 * u2 + 1) (2 * k + 2)

private lemma goodState_step {k : ℕ} {tf ti : BTree} {ps : List (ℕ × ℕ)} {s : StepData}
    (h : GoodState k tf ti ps) (hc : checkStep (tf.get 9) ps k s = true) :
    GoodState (k + 1) tf ti (stepPairsRev k s ++ ps) := by
  have hk_fix : tf.get 9 (applyPairsRev ps k) = k := by
    rw [applyPairsRev_eq_self_of_not_mem (fun p hp => by have := h.mem p hp; omega)]
    exact h.base.fix k (le_refl k)
  refine ⟨⟨h.base.invL, h.base.invR, fun x hx => h.base.fix x (by omega)⟩, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · cases s with
      | s0 => simp [stepPairsRev] at hp1
      | s1 u1 =>
          simp only [checkStep, stepPairsRev, List.mem_cons, List.not_mem_nil, or_false,
            Bool.and_eq_true, decide_eq_true_eq] at hc hp1
          subst hp1; dsimp only; omega
      | s2 u1 u2 =>
          simp only [checkStep, stepPairsRev, List.mem_cons, List.not_mem_nil, or_false,
            Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc hp1
          rcases hp1 with rfl | rfl <;> dsimp only <;> omega
    · have := h.mem p hp2; omega
  · intro i hi
    dsimp only
    rw [applyPairsRev_append]
    cases s with
    | s0 =>
        simp only [checkStep] at hc
        rw [applyPairsRev_step_s0]
        by_cases hik : i = k
        · rw [hik, hk_fix]
          exact prime_of_isPrimeQuad _ _ (by omega) (by omega) hc
        · exact h.primes i (by omega)
    | s1 u1 =>
        simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [applyPairsRev_step_s1]
        by_cases h0 : i = k
        · rw [h0]; simp only [ite_true]
          exact prime_of_isPrimeQuad _ _ (by omega) (by omega) hc.1.2
        · by_cases h1 : i = u1
          · rw [h1]; simp only [show u1 ≠ k by omega, ite_false, ite_true, hk_fix]
            exact prime_of_isPrimeQuad _ _ (by omega) (by omega) hc.2
          · simp only [h0, h1, ite_false]
            exact h.primes i (by omega)
    | s2 u1 u2 =>
        simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
        rw [applyPairsRev_step_s2 k u1 u2 i (by omega) (by omega) hc.1.1.1.2]
        by_cases h0 : i = k
        · rw [h0]; simp only [ite_true]
          exact prime_of_isPrimeQuad _ _ (by omega) (by omega) hc.1.1.2
        · by_cases h1 : i = u1
          · rw [h1]; simp only [show u1 ≠ k by omega, ite_false, ite_true]
            exact prime_of_isPrimeQuad _ _ (by omega) (by omega) hc.1.2
          · by_cases h2 : i = u2
            · rw [h2]; simp only [show u2 ≠ k by omega, show u2 ≠ u1 by exact hc.1.1.1.2.symm,
                ite_false, ite_true, hk_fix]
              exact prime_of_isPrimeQuad _ _ (by omega) (by omega) hc.2
            · simp only [h0, h1, h2, ite_false]
              exact h.primes i (by omega)

private def checkAll (base : ℕ → ℕ) (k : ℕ) (ps : List (ℕ × ℕ)) : List StepData → Bool
  | [] => true
  | s :: rest => checkStep base ps k s && checkAll base (k + 1) (stepPairsRev k s ++ ps) rest

private def applyStepPairs (k : ℕ) (ps : List (ℕ × ℕ)) : List StepData → List (ℕ × ℕ)
  | [] => ps
  | s :: rest => applyStepPairs (k + 1) (stepPairsRev k s ++ ps) rest

private lemma goodState_checkAll : ∀ (steps : List StepData) (k : ℕ) {tf ti : BTree}
    {ps : List (ℕ × ℕ)},
    GoodState k tf ti ps → checkAll (tf.get 9) k ps steps = true →
    GoodState (k + steps.length) tf ti (applyStepPairs k ps steps)
  | [], k, _, _, _, h, _ => by simpa [applyStepPairs] using h
  | s :: rest, k, _, _, _, h, hc => by
      simp only [checkAll, Bool.and_eq_true] at hc
      have h1 := goodState_step h hc.1
      have h2 := goodState_checkAll rest (k + 1) h1 hc.2
      simpa [applyStepPairs, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2

private lemma finEquiv_of_goodState {k : ℕ} {tf ti : BTree} {ps : List (ℕ × ℕ)}
    (h : GoodState k tf ti ps) :
    ∃ g : Fin k ≃ Fin k, ∀ i : Fin k,
      Nat.Prime ((2 * i.val + 1) ^ 2 + (2 * i.val + 1) * (2 * (g i).val + 2) +
        (2 * (g i).val + 2) ^ 2) := by
  let σ : Equiv.Perm ℕ := (pairsEquivRev ps).trans h.base.toEquiv
  have hσ_apply : ∀ x : ℕ, σ x = tf.get 9 (applyPairsRev ps x) := fun x => by
    change tf.get 9 (pairsEquivRev ps x) = tf.get 9 (applyPairsRev ps x)
    rw [pairsEquivRev_apply]
  have hσ_fix : ∀ x : ℕ, k ≤ x → σ x = x := by
    intro x hx
    rw [hσ_apply, applyPairsRev_eq_self_of_not_mem (fun p hp => by have := h.mem p hp; omega)]
    exact h.base.fix x hx
  have hσ_lt : ∀ x : ℕ, x < k → σ x < k := by
    intro x hx
    by_contra hge
    have hfix : σ (σ x) = σ x := hσ_fix (σ x) (by omega)
    have heq : σ x = x := σ.injective hfix
    omega
  have hσ_inv_lt : ∀ x : ℕ, x < k → σ.symm x < k := by
    intro x hx
    by_contra hge
    have hfix : σ (σ.symm x) = σ.symm x := hσ_fix (σ.symm x) (by omega)
    rw [σ.apply_symm_apply] at hfix
    omega
  let g : Fin k ≃ Fin k :=
    { toFun := fun i => ⟨σ i.val, hσ_lt i.val i.isLt⟩
      invFun := fun i => ⟨σ.symm i.val, hσ_inv_lt i.val i.isLt⟩
      left_inv := fun i => Fin.ext (σ.symm_apply_apply i.val)
      right_inv := fun i => Fin.ext (σ.apply_symm_apply i.val) }
  refine ⟨g, fun i => ?_⟩
  have hval : (g i).val = tf.get 9 (applyPairsRev ps i.val) := hσ_apply i.val
  rw [hval]
  exact h.primes i.val i.isLt

private lemma target_of_checkAll : ∀ (steps : List StepData) (k : ℕ) {tf ti : BTree}
    {ps : List (ℕ × ℕ)},
    GoodState k tf ti ps → checkAll (tf.get 9) k ps steps = true →
    ∀ m : ℕ, k ≤ m → m ≤ k + steps.length →
      ∃ g : Fin m ≃ Fin m, ∀ i : Fin m,
        Nat.Prime ((2 * i.val + 1) ^ 2 + (2 * i.val + 1) * (2 * (g i).val + 2) +
          (2 * (g i).val + 2) ^ 2)
  | [], k, _, _, _, h, _, m, h1, h2 => by
      have hm : m = k := by simp only [List.length_nil] at h2; omega
      subst hm
      exact finEquiv_of_goodState h
  | s :: rest, k, _, _, _, h, hc, m, h1, h2 => by
      by_cases hm : m = k
      · subst hm
        exact finEquiv_of_goodState h
      · simp only [checkAll, Bool.and_eq_true] at hc
        exact target_of_checkAll rest (k + 1) (goodState_step h hc.1) hc.2 m
          (by omega) (by simp only [List.length_cons] at h2; omega)

private def tf0 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 2) (.L 7)) (.N (.L 10) (.L 8))) (.N (.N (.L 9) (.L 4)) (.N (.L 3) (.L 6)))) (.N (.N (.N (.L 1) (.L 5)) (.N (.L 0) (.E))) (.E))) (.E)) (.E)) (.E)) (.E)) (.E)
private def ti0 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 10) (.L 8)) (.N (.L 0) (.L 6))) (.N (.N (.L 5) (.L 9)) (.N (.L 7) (.L 1)))) (.N (.N (.N (.L 3) (.L 4)) (.N (.L 2) (.E))) (.E))) (.E)) (.E)) (.E)) (.E)) (.E)
private def tf1 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 30) (.L 18)) (.N (.L 10) (.L 35))) (.N (.N (.L 25) (.L 26)) (.N (.L 15) (.L 6)))) (.N (.N (.N (.L 29) (.L 5)) (.N (.L 21) (.L 11))) (.N (.N (.L 12) (.L 28)) (.N (.L 2) (.L 14))))) (.N (.N (.N (.N (.L 13) (.L 8)) (.N (.L 32) (.L 4))) (.N (.N (.L 20) (.L 9)) (.N (.L 22) (.L 17)))) (.N (.N (.N (.L 24) (.L 34)) (.N (.L 19) (.L 27))) (.N (.N (.L 16) (.L 1)) (.N (.L 3) (.L 31)))))) (.N (.N (.N (.N (.N (.L 7) (.L 33)) (.N (.L 0) (.L 23))) (.E)) (.E)) (.E))) (.E)) (.E)) (.E)
private def ti1 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 34) (.L 29)) (.N (.L 14) (.L 30))) (.N (.N (.L 19) (.L 9)) (.N (.L 7) (.L 32)))) (.N (.N (.N (.L 17) (.L 21)) (.N (.L 2) (.L 11))) (.N (.N (.L 12) (.L 16)) (.N (.L 15) (.L 6))))) (.N (.N (.N (.N (.L 28) (.L 23)) (.N (.L 1) (.L 26))) (.N (.N (.L 20) (.L 10)) (.N (.L 22) (.L 35)))) (.N (.N (.N (.L 24) (.L 4)) (.N (.L 5) (.L 27))) (.N (.N (.L 13) (.L 8)) (.N (.L 0) (.L 31)))))) (.N (.N (.N (.N (.N (.L 18) (.L 33)) (.N (.L 25) (.L 3))) (.E)) (.E)) (.E))) (.E)) (.E)) (.E)
private def tf2 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 39) (.L 18)) (.N (.L 50) (.L 44))) (.N (.N (.L 25) (.L 5)) (.N (.L 48) (.L 55)))) (.N (.N (.N (.L 29) (.L 42)) (.N (.L 54) (.L 11))) (.N (.N (.L 12) (.L 28)) (.N (.L 2) (.L 14))))) (.N (.N (.N (.N (.L 13) (.L 37)) (.N (.L 32) (.L 58))) (.N (.N (.L 20) (.L 9)) (.N (.L 22) (.L 56)))) (.N (.N (.N (.L 24) (.L 34)) (.N (.L 19) (.L 27))) (.N (.N (.L 16) (.L 41)) (.N (.L 3) (.L 49)))))) (.N (.N (.N (.N (.N (.L 7) (.L 33)) (.N (.L 0) (.L 23))) (.N (.N (.L 57) (.L 10)) (.N (.L 35) (.L 30)))) (.N (.N (.N (.L 40) (.L 1)) (.N (.L 60) (.L 4))) (.N (.N (.L 38) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 36) (.L 31)) (.N (.L 8) (.L 21))) (.N (.N (.L 52) (.L 26)) (.N (.L 51) (.L 6)))) (.N (.N (.N (.L 17) (.L 15)) (.N (.L 43) (.L 59))) (.N (.N (.L 53) (.E)) (.E)))))) (.E)) (.E)) (.E)
private def ti2 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 34) (.L 41)) (.N (.L 14) (.L 30))) (.N (.N (.L 43) (.L 5)) (.N (.L 55) (.L 32)))) (.N (.N (.N (.L 50) (.L 21)) (.N (.L 37) (.L 11))) (.N (.N (.L 12) (.L 16)) (.N (.L 15) (.L 57))))) (.N (.N (.N (.N (.L 28) (.L 56)) (.N (.L 1) (.L 26))) (.N (.N (.L 20) (.L 51)) (.N (.L 22) (.L 35)))) (.N (.N (.N (.L 24) (.L 4)) (.N (.L 53) (.L 27))) (.N (.N (.L 13) (.L 8)) (.N (.L 39) (.L 49)))))) (.N (.N (.N (.N (.N (.L 18) (.L 33)) (.N (.L 25) (.L 38))) (.N (.N (.L 48) (.L 17)) (.N (.L 44) (.L 0)))) (.N (.N (.N (.L 40) (.L 29)) (.N (.L 9) (.L 58))) (.N (.N (.L 3) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 6) (.L 31)) (.N (.L 2) (.L 54))) (.N (.N (.L 52) (.L 60)) (.N (.L 10) (.L 7)))) (.N (.N (.N (.L 23) (.L 36)) (.N (.L 19) (.L 59))) (.N (.N (.L 42) (.E)) (.E)))))) (.E)) (.E)) (.E)
private def tf3 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 39) (.L 67)) (.N (.L 71) (.L 74))) (.N (.N (.L 70) (.L 5)) (.N (.L 48) (.L 55)))) (.N (.N (.N (.L 80) (.L 84)) (.N (.L 81) (.L 11))) (.N (.N (.L 12) (.L 28)) (.N (.L 83) (.L 14))))) (.N (.N (.N (.N (.L 13) (.L 37)) (.N (.L 77) (.L 58))) (.N (.N (.L 65) (.L 9)) (.N (.L 22) (.L 56)))) (.N (.N (.N (.L 63) (.L 34)) (.N (.L 68) (.L 27))) (.N (.N (.L 16) (.L 41)) (.N (.L 3) (.L 49)))))) (.N (.N (.N (.N (.N (.L 7) (.L 33)) (.N (.L 72) (.L 23))) (.N (.N (.L 57) (.L 10)) (.N (.L 35) (.L 30)))) (.N (.N (.N (.L 40) (.L 1)) (.N (.L 60) (.L 4))) (.N (.N (.L 38) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 36) (.L 31)) (.N (.L 8) (.L 21))) (.N (.N (.L 52) (.L 26)) (.N (.L 51) (.L 6)))) (.N (.N (.N (.L 17) (.L 15)) (.N (.L 43) (.L 59))) (.N (.N (.L 53) (.L 61)) (.N (.L 62) (.L 24))))))) (.N (.N (.N (.N (.N (.N (.L 64) (.L 50)) (.N (.L 0) (.L 18))) (.N (.N (.L 19) (.L 42)) (.N (.L 25) (.L 20)))) (.N (.N (.N (.L 66) (.L 79)) (.N (.L 44) (.L 54))) (.N (.N (.L 76) (.L 32)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 29) (.L 75)) (.N (.L 82) (.L 2))) (.N (.N (.L 69) (.L 85)) (.E))) (.E))) (.E))) (.E)) (.E)
private def ti3 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 66) (.L 41)) (.N (.L 83) (.L 30))) (.N (.N (.L 43) (.L 5)) (.N (.L 55) (.L 32)))) (.N (.N (.N (.L 50) (.L 21)) (.N (.L 37) (.L 11))) (.N (.N (.L 12) (.L 16)) (.N (.L 15) (.L 57))))) (.N (.N (.N (.N (.L 28) (.L 56)) (.N (.L 67) (.L 68))) (.N (.N (.L 71) (.L 51)) (.N (.L 22) (.L 35)))) (.N (.N (.N (.L 63) (.L 70)) (.N (.L 53) (.L 27))) (.N (.N (.L 13) (.L 80)) (.N (.L 39) (.L 49)))))) (.N (.N (.N (.N (.N (.L 77) (.L 33)) (.N (.L 25) (.L 38))) (.N (.N (.L 48) (.L 17)) (.N (.L 44) (.L 0)))) (.N (.N (.N (.L 40) (.L 29)) (.N (.L 69) (.L 58))) (.N (.N (.L 74) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 6) (.L 31)) (.N (.L 65) (.L 54))) (.N (.N (.L 52) (.L 60)) (.N (.L 75) (.L 7)))) (.N (.N (.N (.L 23) (.L 36)) (.N (.L 19) (.L 59))) (.N (.N (.L 42) (.L 61)) (.N (.L 62) (.L 24))))))) (.N (.N (.N (.N (.N (.N (.L 64) (.L 20)) (.N (.L 72) (.L 1))) (.N (.N (.L 26) (.L 84)) (.N (.L 4) (.L 2)))) (.N (.N (.N (.L 34) (.L 79)) (.N (.L 3) (.L 81))) (.N (.N (.L 76) (.L 18)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 8) (.L 10)) (.N (.L 82) (.L 14))) (.N (.N (.L 9) (.L 85)) (.E))) (.E))) (.E))) (.E)) (.E)
private def tf4 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 108) (.L 67)) (.N (.L 71) (.L 74))) (.N (.N (.L 100) (.L 5)) (.N (.L 48) (.L 55)))) (.N (.N (.N (.L 80) (.L 105)) (.N (.L 88) (.L 110))) (.N (.N (.L 12) (.L 94)) (.N (.L 83) (.L 99))))) (.N (.N (.N (.N (.L 91) (.L 37)) (.N (.L 77) (.L 58))) (.N (.N (.L 98) (.L 9)) (.N (.L 22) (.L 56)))) (.N (.N (.N (.L 93) (.L 34)) (.N (.L 68) (.L 27))) (.N (.N (.L 16) (.L 41)) (.N (.L 3) (.L 49)))))) (.N (.N (.N (.N (.N (.L 107) (.L 33)) (.N (.L 72) (.L 23))) (.N (.N (.L 57) (.L 10)) (.N (.L 86) (.L 30)))) (.N (.N (.N (.L 40) (.L 1)) (.N (.L 60) (.L 106))) (.N (.N (.L 38) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 36) (.L 31)) (.N (.L 8) (.L 21))) (.N (.N (.L 52) (.L 26)) (.N (.L 51) (.L 6)))) (.N (.N (.N (.L 17) (.L 15)) (.N (.L 43) (.L 59))) (.N (.N (.L 53) (.L 61)) (.N (.L 62) (.L 24))))))) (.N (.N (.N (.N (.N (.N (.L 64) (.L 50)) (.N (.L 0) (.L 18))) (.N (.N (.L 19) (.L 42)) (.N (.L 25) (.L 20)))) (.N (.N (.N (.L 66) (.L 79)) (.N (.L 44) (.L 54))) (.N (.N (.L 76) (.L 32)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 29) (.L 75)) (.N (.L 82) (.L 101))) (.N (.N (.L 69) (.L 85)) (.N (.L 35) (.L 87)))) (.N (.N (.N (.L 81) (.L 89)) (.N (.L 84) (.L 13))) (.N (.N (.L 92) (.L 63)) (.N (.L 28) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 65) (.L 14))) (.N (.N (.L 70) (.L 2)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 90)) (.N (.L 4) (.L 7))) (.N (.N (.L 39) (.L 109)) (.N (.L 11) (.E))))) (.E)))) (.E)) (.E)
private def ti4 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 66) (.L 41)) (.N (.L 101) (.L 30))) (.N (.N (.L 106) (.L 5)) (.N (.L 55) (.L 107)))) (.N (.N (.N (.L 50) (.L 21)) (.N (.L 37) (.L 110))) (.N (.N (.L 12) (.L 91)) (.N (.L 99) (.L 57))))) (.N (.N (.N (.N (.L 28) (.L 56)) (.N (.L 67) (.L 68))) (.N (.N (.L 71) (.L 51)) (.N (.L 22) (.L 35)))) (.N (.N (.N (.L 63) (.L 70)) (.N (.L 53) (.L 27))) (.N (.N (.L 94) (.L 80)) (.N (.L 39) (.L 49)))))) (.N (.N (.N (.N (.N (.L 77) (.L 33)) (.N (.L 25) (.L 86))) (.N (.N (.L 48) (.L 17)) (.N (.L 44) (.L 108)))) (.N (.N (.N (.L 40) (.L 29)) (.N (.L 69) (.L 58))) (.N (.N (.L 74) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 6) (.L 31)) (.N (.L 65) (.L 54))) (.N (.N (.L 52) (.L 60)) (.N (.L 75) (.L 7)))) (.N (.N (.N (.L 23) (.L 36)) (.N (.L 19) (.L 59))) (.N (.N (.L 42) (.L 61)) (.N (.L 62) (.L 93))))))) (.N (.N (.N (.N (.N (.N (.L 64) (.L 98)) (.N (.L 72) (.L 1))) (.N (.N (.L 26) (.L 84)) (.N (.L 100) (.L 2)))) (.N (.N (.N (.L 34) (.L 79)) (.N (.L 3) (.L 81))) (.N (.N (.L 76) (.L 18)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 8) (.L 88)) (.N (.L 82) (.L 14))) (.N (.N (.L 90) (.L 85)) (.N (.L 38) (.L 87)))) (.N (.N (.N (.L 10) (.L 89)) (.N (.L 105) (.L 16))) (.N (.N (.L 92) (.L 24)) (.N (.L 13) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 20) (.L 15))) (.N (.N (.L 4) (.L 83)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 9)) (.N (.L 43) (.L 32))) (.N (.N (.L 0) (.L 109)) (.N (.L 11) (.E))))) (.E)))) (.E)) (.E)
private def tf5 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 132) (.L 67)) (.N (.L 71) (.L 126))) (.N (.N (.L 133) (.L 130)) (.N (.L 120) (.L 121)))) (.N (.N (.N (.L 80) (.L 105)) (.N (.L 127) (.L 119))) (.N (.N (.L 135) (.L 94)) (.N (.L 83) (.L 99))))) (.N (.N (.N (.N (.L 91) (.L 37)) (.N (.L 128) (.L 58))) (.N (.N (.L 98) (.L 9)) (.N (.L 22) (.L 56)))) (.N (.N (.N (.L 93) (.L 114)) (.N (.L 68) (.L 111))) (.N (.N (.L 16) (.L 134)) (.N (.L 3) (.L 49)))))) (.N (.N (.N (.N (.N (.L 131) (.L 33)) (.N (.L 72) (.L 23))) (.N (.N (.L 57) (.L 10)) (.N (.L 86) (.L 123)))) (.N (.N (.N (.L 40) (.L 1)) (.N (.L 117) (.L 106))) (.N (.N (.L 38) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 36) (.L 31)) (.N (.L 8) (.L 21))) (.N (.N (.L 112) (.L 26)) (.N (.L 51) (.L 6)))) (.N (.N (.N (.L 17) (.L 15)) (.N (.L 43) (.L 59))) (.N (.N (.L 53) (.L 61)) (.N (.L 62) (.L 24))))))) (.N (.N (.N (.N (.N (.N (.L 115) (.L 50)) (.N (.L 0) (.L 18))) (.N (.N (.L 19) (.L 42)) (.N (.L 25) (.L 20)))) (.N (.N (.N (.L 66) (.L 79)) (.N (.L 44) (.L 54))) (.N (.N (.L 76) (.L 32)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 29) (.L 75)) (.N (.L 82) (.L 101))) (.N (.N (.L 69) (.L 85)) (.N (.L 35) (.L 87)))) (.N (.N (.N (.L 124) (.L 89)) (.N (.L 84) (.L 13))) (.N (.N (.L 92) (.L 63)) (.N (.L 28) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 65) (.L 14))) (.N (.N (.L 70) (.L 2)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 90)) (.N (.L 4) (.L 7))) (.N (.N (.L 39) (.L 109)) (.N (.L 11) (.L 27))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 5) (.L 64))) (.N (.N (.L 116) (.L 60)) (.N (.L 118) (.L 110)))) (.N (.N (.N (.L 48) (.L 55)) (.N (.L 122) (.L 30))) (.N (.N (.L 81) (.L 125)) (.N (.L 74) (.L 88)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 77) (.L 129)) (.N (.L 34) (.L 107))) (.N (.N (.L 108) (.L 100)) (.N (.L 41) (.L 12)))) (.E)) (.E)) (.E)) (.E))) (.E)
private def ti5 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 66) (.L 41)) (.N (.L 101) (.L 30))) (.N (.N (.L 106) (.L 114)) (.N (.L 55) (.L 107)))) (.N (.N (.N (.L 50) (.L 21)) (.N (.L 37) (.L 110))) (.N (.N (.L 135) (.L 91)) (.N (.L 99) (.L 57))))) (.N (.N (.N (.N (.L 28) (.L 56)) (.N (.L 67) (.L 68))) (.N (.N (.L 71) (.L 51)) (.N (.L 22) (.L 35)))) (.N (.N (.N (.L 63) (.L 70)) (.N (.L 53) (.L 111))) (.N (.N (.L 94) (.L 80)) (.N (.L 123) (.L 49)))))) (.N (.N (.N (.N (.N (.L 77) (.L 33)) (.N (.L 130) (.L 86))) (.N (.N (.L 48) (.L 17)) (.N (.L 44) (.L 108)))) (.N (.N (.N (.L 40) (.L 134)) (.N (.L 69) (.L 58))) (.N (.N (.L 74) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 120) (.L 31)) (.N (.L 65) (.L 54))) (.N (.N (.L 112) (.L 60)) (.N (.L 75) (.L 121)))) (.N (.N (.N (.L 23) (.L 36)) (.N (.L 19) (.L 59))) (.N (.N (.L 117) (.L 61)) (.N (.L 62) (.L 93))))))) (.N (.N (.N (.N (.N (.N (.L 115) (.L 98)) (.N (.L 72) (.L 1))) (.N (.N (.L 26) (.L 84)) (.N (.L 100) (.L 2)))) (.N (.N (.N (.L 34) (.L 79)) (.N (.L 126) (.L 81))) (.N (.N (.L 76) (.L 128)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 8) (.L 124)) (.N (.L 82) (.L 14))) (.N (.N (.L 90) (.L 85)) (.N (.L 38) (.L 87)))) (.N (.N (.N (.L 127) (.L 89)) (.N (.L 105) (.L 16))) (.N (.N (.L 92) (.L 24)) (.N (.L 13) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 20) (.L 15))) (.N (.N (.L 133) (.L 83)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 9)) (.N (.L 43) (.L 131))) (.N (.N (.L 132) (.L 109)) (.N (.L 119) (.L 27))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 25) (.L 64))) (.N (.N (.L 116) (.L 42)) (.N (.L 118) (.L 11)))) (.N (.N (.N (.L 6) (.L 7)) (.N (.L 122) (.L 39))) (.N (.N (.L 88) (.L 125)) (.N (.L 3) (.L 10)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 18) (.L 129)) (.N (.L 5) (.L 32))) (.N (.N (.L 0) (.L 4)) (.N (.L 29) (.L 12)))) (.E)) (.E)) (.E)) (.E))) (.E)
private def tf6 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 156) (.L 67)) (.N (.L 71) (.L 126))) (.N (.N (.L 133) (.L 137)) (.N (.L 120) (.L 121)))) (.N (.N (.N (.L 80) (.L 150)) (.N (.L 127) (.L 149))) (.N (.N (.L 135) (.L 136)) (.N (.L 83) (.L 99))))) (.N (.N (.N (.N (.L 91) (.L 37)) (.N (.L 158) (.L 58))) (.N (.N (.L 98) (.L 9)) (.N (.L 22) (.L 56)))) (.N (.N (.N (.L 93) (.L 114)) (.N (.L 68) (.L 111))) (.N (.N (.L 16) (.L 134)) (.N (.L 3) (.L 49)))))) (.N (.N (.N (.N (.N (.L 140) (.L 33)) (.N (.L 154) (.L 23))) (.N (.N (.L 57) (.L 10)) (.N (.L 86) (.L 123)))) (.N (.N (.N (.L 40) (.L 146)) (.N (.L 117) (.L 106))) (.N (.N (.L 38) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 36) (.L 31)) (.N (.L 8) (.L 21))) (.N (.N (.L 112) (.L 26)) (.N (.L 159) (.L 142)))) (.N (.N (.N (.L 143) (.L 15)) (.N (.L 145) (.L 59))) (.N (.N (.L 53) (.L 61)) (.N (.L 155) (.L 24))))))) (.N (.N (.N (.N (.N (.N (.L 115) (.L 50)) (.N (.L 0) (.L 18))) (.N (.N (.L 19) (.L 42)) (.N (.L 25) (.L 20)))) (.N (.N (.N (.L 147) (.L 79)) (.N (.L 44) (.L 54))) (.N (.N (.L 76) (.L 32)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 29) (.L 75)) (.N (.L 82) (.L 101))) (.N (.N (.L 69) (.L 85)) (.N (.L 35) (.L 87)))) (.N (.N (.N (.L 124) (.L 89)) (.N (.L 84) (.L 13))) (.N (.N (.L 92) (.L 63)) (.N (.L 148) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 65) (.L 14))) (.N (.N (.L 70) (.L 2)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 90)) (.N (.L 4) (.L 7))) (.N (.N (.L 39) (.L 109)) (.N (.L 11) (.L 27))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 5) (.L 64))) (.N (.N (.L 116) (.L 60)) (.N (.L 118) (.L 110)))) (.N (.N (.N (.L 48) (.L 55)) (.N (.L 122) (.L 30))) (.N (.N (.L 81) (.L 125)) (.N (.L 74) (.L 88)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 77) (.L 129)) (.N (.L 34) (.L 107))) (.N (.N (.L 108) (.L 100)) (.N (.L 41) (.L 12)))) (.N (.N (.N (.L 94) (.L 130)) (.N (.L 138) (.L 139))) (.N (.N (.L 131) (.L 141)) (.N (.L 6) (.L 17))))) (.N (.N (.N (.N (.L 144) (.L 43)) (.N (.L 1) (.L 66))) (.N (.N (.L 28) (.L 119)) (.N (.L 105) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 72) (.L 62))) (.N (.N (.L 132) (.L 157)) (.N (.L 128) (.L 51)))))) (.N (.N (.N (.N (.N (.L 160) (.E)) (.E)) (.E)) (.E)) (.E))) (.E))) (.E)
private def ti6 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 66) (.L 146)) (.N (.L 101) (.L 30))) (.N (.N (.L 106) (.L 114)) (.N (.L 142) (.L 107)))) (.N (.N (.N (.L 50) (.L 21)) (.N (.L 37) (.L 110))) (.N (.N (.L 135) (.L 91)) (.N (.L 99) (.L 57))))) (.N (.N (.N (.N (.L 28) (.L 143)) (.N (.L 67) (.L 68))) (.N (.N (.L 71) (.L 51)) (.N (.L 22) (.L 35)))) (.N (.N (.N (.L 63) (.L 70)) (.N (.L 53) (.L 111))) (.N (.N (.L 148) (.L 80)) (.N (.L 123) (.L 49)))))) (.N (.N (.N (.N (.N (.L 77) (.L 33)) (.N (.L 130) (.L 86))) (.N (.N (.L 48) (.L 17)) (.N (.L 44) (.L 108)))) (.N (.N (.N (.L 40) (.L 134)) (.N (.L 69) (.L 145))) (.N (.N (.L 74) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 120) (.L 31)) (.N (.L 65) (.L 159))) (.N (.N (.L 112) (.L 60)) (.N (.L 75) (.L 121)))) (.N (.N (.N (.L 23) (.L 36)) (.N (.L 19) (.L 59))) (.N (.N (.L 117) (.L 61)) (.N (.L 155) (.L 93))))))) (.N (.N (.N (.N (.N (.N (.L 115) (.L 98)) (.N (.L 147) (.L 1))) (.N (.N (.L 26) (.L 84)) (.N (.L 100) (.L 2)))) (.N (.N (.N (.L 154) (.L 79)) (.N (.L 126) (.L 81))) (.N (.N (.L 76) (.L 128)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 8) (.L 124)) (.N (.L 82) (.L 14))) (.N (.N (.L 90) (.L 85)) (.N (.L 38) (.L 87)))) (.N (.N (.N (.L 127) (.L 89)) (.N (.L 105) (.L 16))) (.N (.N (.L 92) (.L 24)) (.N (.L 136) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 20) (.L 15))) (.N (.N (.L 133) (.L 83)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 150)) (.N (.L 43) (.L 131))) (.N (.N (.L 132) (.L 109)) (.N (.L 119) (.L 27))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 25) (.L 64))) (.N (.N (.L 116) (.L 42)) (.N (.L 118) (.L 149)))) (.N (.N (.N (.L 6) (.L 7)) (.N (.L 122) (.L 39))) (.N (.N (.L 88) (.L 125)) (.N (.L 3) (.L 10)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 158) (.L 129)) (.N (.L 137) (.L 140))) (.N (.N (.L 156) (.L 4)) (.N (.L 29) (.L 12)))) (.N (.N (.N (.L 13) (.L 5)) (.N (.L 138) (.L 139))) (.N (.N (.L 32) (.L 141)) (.N (.L 55) (.L 56))))) (.N (.N (.N (.N (.L 144) (.L 58)) (.N (.L 41) (.L 72))) (.N (.N (.L 94) (.L 11)) (.N (.L 9) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 34) (.L 62))) (.N (.N (.L 0) (.L 157)) (.N (.L 18) (.L 54)))))) (.N (.N (.N (.N (.N (.L 160) (.E)) (.E)) (.E)) (.E)) (.E))) (.E))) (.E)
private def tf7 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 156) (.L 172)) (.N (.L 185) (.L 177))) (.N (.N (.L 133) (.L 137)) (.N (.L 120) (.L 121)))) (.N (.N (.N (.L 80) (.L 162)) (.N (.L 127) (.L 149))) (.N (.N (.L 135) (.L 136)) (.N (.L 83) (.L 183))))) (.N (.N (.N (.N (.L 91) (.L 37)) (.N (.L 158) (.L 58))) (.N (.N (.L 98) (.L 9)) (.N (.L 181) (.L 56)))) (.N (.N (.N (.L 93) (.L 114)) (.N (.L 173) (.L 168))) (.N (.N (.L 16) (.L 134)) (.N (.L 3) (.L 49)))))) (.N (.N (.N (.N (.N (.L 140) (.L 33)) (.N (.L 184) (.L 23))) (.N (.N (.L 57) (.L 10)) (.N (.L 182) (.L 180)))) (.N (.N (.N (.L 40) (.L 170)) (.N (.L 117) (.L 106))) (.N (.N (.L 164) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 36) (.L 31)) (.N (.L 8) (.L 174))) (.N (.N (.L 112) (.L 26)) (.N (.L 159) (.L 142)))) (.N (.N (.N (.L 143) (.L 15)) (.N (.L 145) (.L 59))) (.N (.N (.L 53) (.L 61)) (.N (.L 155) (.L 24))))))) (.N (.N (.N (.N (.N (.N (.L 115) (.L 50)) (.N (.L 0) (.L 18))) (.N (.N (.L 19) (.L 42)) (.N (.L 25) (.L 161)))) (.N (.N (.N (.L 147) (.L 79)) (.N (.L 44) (.L 54))) (.N (.N (.L 76) (.L 32)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 29) (.L 75)) (.N (.L 82) (.L 101))) (.N (.N (.L 69) (.L 85)) (.N (.L 35) (.L 87)))) (.N (.N (.N (.L 124) (.L 89)) (.N (.L 84) (.L 13))) (.N (.N (.L 92) (.L 63)) (.N (.L 163) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 65) (.L 14))) (.N (.N (.L 70) (.L 2)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 90)) (.N (.L 4) (.L 7))) (.N (.N (.L 39) (.L 109)) (.N (.L 11) (.L 27))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 5) (.L 169))) (.N (.N (.L 116) (.L 60)) (.N (.L 118) (.L 110)))) (.N (.N (.N (.L 48) (.L 55)) (.N (.L 122) (.L 30))) (.N (.N (.L 81) (.L 125)) (.N (.L 74) (.L 175)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 77) (.L 129)) (.N (.L 34) (.L 107))) (.N (.N (.L 108) (.L 100)) (.N (.L 41) (.L 12)))) (.N (.N (.N (.L 94) (.L 130)) (.N (.L 138) (.L 139))) (.N (.N (.L 131) (.L 141)) (.N (.L 6) (.L 17))))) (.N (.N (.N (.N (.L 144) (.L 43)) (.N (.L 1) (.L 66))) (.N (.N (.L 28) (.L 119)) (.N (.L 105) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 72) (.L 62))) (.N (.N (.L 132) (.L 157)) (.N (.L 128) (.L 51)))))) (.N (.N (.N (.N (.N (.L 160) (.L 20)) (.N (.L 150) (.L 148))) (.N (.N (.L 38) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 111) (.L 64)) (.N (.L 146) (.L 21))) (.N (.N (.L 67) (.L 68)) (.N (.L 171) (.L 88))))) (.N (.N (.N (.N (.L 176) (.L 126)) (.N (.L 178) (.L 179))) (.N (.N (.L 123) (.L 22)) (.N (.L 86) (.L 99)))) (.N (.N (.N (.L 154) (.L 71)) (.E)) (.E))))) (.E))) (.E)
private def ti7 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 66) (.L 146)) (.N (.L 101) (.L 30))) (.N (.N (.L 106) (.L 114)) (.N (.L 142) (.L 107)))) (.N (.N (.N (.L 50) (.L 21)) (.N (.L 37) (.L 110))) (.N (.N (.L 135) (.L 91)) (.N (.L 99) (.L 57))))) (.N (.N (.N (.N (.L 28) (.L 143)) (.N (.L 67) (.L 68))) (.N (.N (.L 161) (.L 171)) (.N (.L 181) (.L 35)))) (.N (.N (.N (.L 63) (.L 70)) (.N (.L 53) (.L 111))) (.N (.N (.L 148) (.L 80)) (.N (.L 123) (.L 49)))))) (.N (.N (.N (.N (.N (.L 77) (.L 33)) (.N (.L 130) (.L 86))) (.N (.N (.L 48) (.L 17)) (.N (.L 164) (.L 108)))) (.N (.N (.N (.L 40) (.L 134)) (.N (.L 69) (.L 145))) (.N (.N (.L 74) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 120) (.L 31)) (.N (.L 65) (.L 159))) (.N (.N (.L 112) (.L 60)) (.N (.L 75) (.L 121)))) (.N (.N (.N (.L 23) (.L 36)) (.N (.L 19) (.L 59))) (.N (.N (.L 117) (.L 61)) (.N (.L 155) (.L 93))))))) (.N (.N (.N (.N (.N (.N (.L 169) (.L 98)) (.N (.L 147) (.L 172))) (.N (.N (.L 173) (.L 84)) (.N (.L 100) (.L 185)))) (.N (.N (.N (.L 154) (.L 79)) (.N (.L 126) (.L 81))) (.N (.N (.L 76) (.L 128)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 8) (.L 124)) (.N (.L 82) (.L 14))) (.N (.N (.L 90) (.L 85)) (.N (.L 182) (.L 87)))) (.N (.N (.N (.L 175) (.L 89)) (.N (.L 105) (.L 16))) (.N (.N (.L 92) (.L 24)) (.N (.L 136) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 20) (.L 183))) (.N (.N (.L 133) (.L 83)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 150)) (.N (.L 43) (.L 131))) (.N (.N (.L 132) (.L 109)) (.N (.L 119) (.L 168))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 25) (.L 64))) (.N (.N (.L 116) (.L 42)) (.N (.L 118) (.L 149)))) (.N (.N (.N (.L 6) (.L 7)) (.N (.L 122) (.L 180))) (.N (.N (.L 88) (.L 125)) (.N (.L 177) (.L 10)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 158) (.L 129)) (.N (.L 137) (.L 140))) (.N (.N (.L 156) (.L 4)) (.N (.L 29) (.L 12)))) (.N (.N (.N (.L 13) (.L 5)) (.N (.L 138) (.L 139))) (.N (.N (.L 32) (.L 141)) (.N (.L 55) (.L 56))))) (.N (.N (.N (.N (.L 144) (.L 58)) (.N (.L 170) (.L 72))) (.N (.N (.L 163) (.L 11)) (.N (.L 162) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 184) (.L 62))) (.N (.N (.L 0) (.L 157)) (.N (.L 18) (.L 54)))))) (.N (.N (.N (.N (.N (.L 160) (.L 71)) (.N (.L 9) (.L 94))) (.N (.N (.L 44) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 27) (.L 115)) (.N (.L 41) (.L 174))) (.N (.N (.L 1) (.L 26)) (.N (.L 51) (.L 127))))) (.N (.N (.N (.N (.L 176) (.L 3)) (.N (.L 178) (.L 179))) (.N (.N (.L 39) (.L 22)) (.N (.L 38) (.L 15)))) (.N (.N (.N (.L 34) (.L 2)) (.E)) (.E))))) (.E))) (.E)
private def tf8 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 156) (.L 193)) (.N (.L 206) (.L 177))) (.N (.N (.L 133) (.L 194)) (.N (.L 120) (.L 121)))) (.N (.N (.N (.L 80) (.L 162)) (.N (.L 127) (.L 149))) (.N (.N (.L 135) (.L 136)) (.N (.L 83) (.L 192))))) (.N (.N (.N (.N (.L 91) (.L 37)) (.N (.L 186) (.L 58))) (.N (.N (.L 98) (.L 9)) (.N (.L 181) (.L 56)))) (.N (.N (.N (.L 93) (.L 114)) (.N (.L 173) (.L 168))) (.N (.N (.L 16) (.L 134)) (.N (.L 3) (.L 205)))))) (.N (.N (.N (.N (.N (.L 191) (.L 207)) (.N (.L 184) (.L 23))) (.N (.N (.L 57) (.L 10)) (.N (.L 182) (.L 180)))) (.N (.N (.N (.L 40) (.L 170)) (.N (.L 117) (.L 106))) (.N (.N (.L 164) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 36) (.L 31)) (.N (.L 8) (.L 204))) (.N (.N (.L 112) (.L 26)) (.N (.L 159) (.L 196)))) (.N (.N (.N (.L 143) (.L 15)) (.N (.L 145) (.L 59))) (.N (.N (.L 53) (.L 61)) (.N (.L 197) (.L 24))))))) (.N (.N (.N (.N (.N (.N (.L 115) (.L 50)) (.N (.L 0) (.L 18))) (.N (.N (.L 200) (.L 42)) (.N (.L 25) (.L 161)))) (.N (.N (.N (.L 147) (.L 79)) (.N (.L 44) (.L 54))) (.N (.N (.L 76) (.L 32)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 29) (.L 201)) (.N (.L 82) (.L 101))) (.N (.N (.L 69) (.L 85)) (.N (.L 35) (.L 210)))) (.N (.N (.N (.L 124) (.L 89)) (.N (.L 84) (.L 13))) (.N (.N (.L 92) (.L 63)) (.N (.L 163) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 65) (.L 14))) (.N (.N (.L 70) (.L 203)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 90)) (.N (.L 4) (.L 7))) (.N (.N (.L 39) (.L 109)) (.N (.L 11) (.L 27))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 5) (.L 169))) (.N (.N (.L 116) (.L 60)) (.N (.L 118) (.L 110)))) (.N (.N (.N (.L 48) (.L 55)) (.N (.L 122) (.L 30))) (.N (.N (.L 81) (.L 125)) (.N (.L 74) (.L 175)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 77) (.L 129)) (.N (.L 34) (.L 107))) (.N (.N (.L 108) (.L 100)) (.N (.L 41) (.L 12)))) (.N (.N (.N (.L 94) (.L 130)) (.N (.L 138) (.L 139))) (.N (.N (.L 131) (.L 141)) (.N (.L 6) (.L 17))))) (.N (.N (.N (.N (.L 189) (.L 43)) (.N (.L 1) (.L 66))) (.N (.N (.L 28) (.L 119)) (.N (.L 105) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 72) (.L 62))) (.N (.N (.L 132) (.L 157)) (.N (.L 128) (.L 51)))))) (.N (.N (.N (.N (.N (.L 160) (.L 20)) (.N (.L 150) (.L 148))) (.N (.N (.L 38) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 111) (.L 64)) (.N (.L 146) (.L 21))) (.N (.N (.L 67) (.L 68)) (.N (.L 171) (.L 88))))) (.N (.N (.N (.N (.L 176) (.L 126)) (.N (.L 178) (.L 179))) (.N (.N (.L 123) (.L 22)) (.N (.L 86) (.L 99)))) (.N (.N (.N (.L 154) (.L 71)) (.N (.L 158) (.L 187))) (.N (.N (.L 140) (.L 144)) (.N (.L 190) (.L 188))))))) (.N (.N (.N (.N (.N (.N (.L 183) (.L 172)) (.N (.L 137) (.L 195))) (.N (.N (.L 142) (.L 155)) (.N (.L 33) (.L 199)))) (.N (.N (.N (.L 19) (.L 75)) (.N (.L 202) (.L 2))) (.N (.N (.L 174) (.L 49)) (.N (.L 185) (.L 198))))) (.N (.N (.N (.N (.L 208) (.L 209)) (.N (.L 87) (.E))) (.E)) (.E))) (.E)))) (.E)
private def ti8 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 66) (.L 146)) (.N (.L 203) (.L 30))) (.N (.N (.L 106) (.L 114)) (.N (.L 142) (.L 107)))) (.N (.N (.N (.L 50) (.L 21)) (.N (.L 37) (.L 110))) (.N (.N (.L 135) (.L 91)) (.N (.L 99) (.L 57))))) (.N (.N (.N (.N (.L 28) (.L 143)) (.N (.L 67) (.L 200))) (.N (.N (.L 161) (.L 171)) (.N (.L 181) (.L 35)))) (.N (.N (.N (.L 63) (.L 70)) (.N (.L 53) (.L 111))) (.N (.N (.L 148) (.L 80)) (.N (.L 123) (.L 49)))))) (.N (.N (.N (.N (.N (.L 77) (.L 198)) (.N (.L 130) (.L 86))) (.N (.N (.L 48) (.L 17)) (.N (.L 164) (.L 108)))) (.N (.N (.N (.L 40) (.L 134)) (.N (.L 69) (.L 145))) (.N (.N (.L 74) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 120) (.L 205)) (.N (.L 65) (.L 159))) (.N (.N (.L 112) (.L 60)) (.N (.L 75) (.L 121)))) (.N (.N (.N (.L 23) (.L 36)) (.N (.L 19) (.L 59))) (.N (.N (.L 117) (.L 61)) (.N (.L 155) (.L 93))))))) (.N (.N (.N (.N (.N (.N (.L 169) (.L 98)) (.N (.L 147) (.L 172))) (.N (.N (.L 173) (.L 84)) (.N (.L 100) (.L 185)))) (.N (.N (.N (.L 154) (.L 79)) (.N (.L 126) (.L 201))) (.N (.N (.L 76) (.L 128)) (.N (.L 78) (.L 73))))) (.N (.N (.N (.N (.L 8) (.L 124)) (.N (.L 82) (.L 14))) (.N (.N (.L 90) (.L 85)) (.N (.L 182) (.L 210)))) (.N (.N (.N (.L 175) (.L 89)) (.N (.L 105) (.L 16))) (.N (.N (.L 92) (.L 24)) (.N (.L 136) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 20) (.L 183))) (.N (.N (.L 133) (.L 83)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 150)) (.N (.L 43) (.L 131))) (.N (.N (.L 132) (.L 109)) (.N (.L 119) (.L 168))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 25) (.L 64))) (.N (.N (.L 116) (.L 42)) (.N (.L 118) (.L 149)))) (.N (.N (.N (.L 6) (.L 7)) (.N (.L 122) (.L 180))) (.N (.N (.L 88) (.L 125)) (.N (.L 177) (.L 10)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 158) (.L 129)) (.N (.L 137) (.L 140))) (.N (.N (.L 156) (.L 4)) (.N (.L 29) (.L 12)))) (.N (.N (.N (.L 13) (.L 194)) (.N (.L 138) (.L 139))) (.N (.N (.L 188) (.L 141)) (.N (.L 196) (.L 56))))) (.N (.N (.N (.N (.L 189) (.L 58)) (.N (.L 170) (.L 72))) (.N (.N (.L 163) (.L 11)) (.N (.L 162) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 184) (.L 197))) (.N (.N (.L 0) (.L 157)) (.N (.L 186) (.L 54)))))) (.N (.N (.N (.N (.N (.L 160) (.L 71)) (.N (.L 9) (.L 94))) (.N (.N (.L 44) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 27) (.L 115)) (.N (.L 41) (.L 174))) (.N (.N (.L 193) (.L 26)) (.N (.L 204) (.L 127))))) (.N (.N (.N (.N (.L 176) (.L 3)) (.N (.L 178) (.L 179))) (.N (.N (.L 39) (.L 22)) (.N (.L 38) (.L 192)))) (.N (.N (.N (.L 34) (.L 206)) (.N (.L 18) (.L 187))) (.N (.N (.L 191) (.L 144)) (.N (.L 190) (.L 32))))))) (.N (.N (.N (.N (.N (.N (.L 15) (.L 1)) (.N (.L 5) (.L 195))) (.N (.N (.L 55) (.L 62)) (.N (.L 207) (.L 199)))) (.N (.N (.N (.L 68) (.L 81)) (.N (.L 202) (.L 101))) (.N (.N (.L 51) (.L 31)) (.N (.L 2) (.L 33))))) (.N (.N (.N (.N (.L 208) (.L 209)) (.N (.L 87) (.E))) (.E)) (.E))) (.E)))) (.E)
private def tf9 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 156) (.L 217)) (.N (.L 227) (.L 177))) (.N (.N (.L 133) (.L 194)) (.N (.L 120) (.L 121)))) (.N (.N (.N (.L 80) (.L 162)) (.N (.L 226) (.L 149))) (.N (.N (.L 135) (.L 136)) (.N (.L 212) (.L 192))))) (.N (.N (.N (.N (.L 91) (.L 37)) (.N (.L 186) (.L 58))) (.N (.N (.L 233) (.L 9)) (.N (.L 181) (.L 56)))) (.N (.N (.N (.L 231) (.L 114)) (.N (.L 173) (.L 168))) (.N (.N (.L 16) (.L 134)) (.N (.L 3) (.L 205)))))) (.N (.N (.N (.N (.N (.L 191) (.L 207)) (.N (.L 184) (.L 23))) (.N (.N (.L 213) (.L 211)) (.N (.L 182) (.L 180)))) (.N (.N (.N (.L 40) (.L 224)) (.N (.L 117) (.L 106))) (.N (.N (.L 164) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 36) (.L 223)) (.N (.L 8) (.L 204))) (.N (.N (.L 112) (.L 26)) (.N (.L 159) (.L 196)))) (.N (.N (.N (.L 143) (.L 15)) (.N (.L 229) (.L 59))) (.N (.N (.L 215) (.L 61)) (.N (.L 197) (.L 216))))))) (.N (.N (.N (.N (.N (.N (.L 115) (.L 50)) (.N (.L 0) (.L 18))) (.N (.N (.L 200) (.L 42)) (.N (.L 25) (.L 161)))) (.N (.N (.N (.L 147) (.L 79)) (.N (.L 44) (.L 54))) (.N (.N (.L 76) (.L 32)) (.N (.L 234) (.L 73))))) (.N (.N (.N (.N (.L 29) (.L 201)) (.N (.L 82) (.L 101))) (.N (.N (.L 69) (.L 85)) (.N (.L 35) (.L 210)))) (.N (.N (.N (.L 124) (.L 89)) (.N (.L 84) (.L 13))) (.N (.N (.L 92) (.L 63)) (.N (.L 163) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 65) (.L 14))) (.N (.N (.L 70) (.L 203)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 90)) (.N (.L 4) (.L 7))) (.N (.N (.L 39) (.L 109)) (.N (.L 11) (.L 27))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 5) (.L 169))) (.N (.N (.L 116) (.L 60)) (.N (.L 118) (.L 110)))) (.N (.N (.N (.L 48) (.L 55)) (.N (.L 122) (.L 30))) (.N (.N (.L 81) (.L 125)) (.N (.L 74) (.L 175)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 230) (.L 219)) (.N (.L 34) (.L 107))) (.N (.N (.L 108) (.L 100)) (.N (.L 41) (.L 12)))) (.N (.N (.N (.L 94) (.L 130)) (.N (.L 138) (.L 139))) (.N (.N (.L 131) (.L 141)) (.N (.L 6) (.L 17))))) (.N (.N (.N (.N (.L 189) (.L 43)) (.N (.L 1) (.L 66))) (.N (.N (.L 28) (.L 119)) (.N (.L 105) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 72) (.L 62))) (.N (.N (.L 132) (.L 157)) (.N (.L 128) (.L 51)))))) (.N (.N (.N (.N (.N (.L 160) (.L 20)) (.N (.L 150) (.L 148))) (.N (.N (.L 38) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 111) (.L 64)) (.N (.L 146) (.L 21))) (.N (.N (.L 67) (.L 68)) (.N (.L 171) (.L 88))))) (.N (.N (.N (.N (.L 176) (.L 126)) (.N (.L 178) (.L 179))) (.N (.N (.L 123) (.L 22)) (.N (.L 86) (.L 99)))) (.N (.N (.N (.L 154) (.L 71)) (.N (.L 158) (.L 187))) (.N (.N (.L 140) (.L 144)) (.N (.L 190) (.L 188))))))) (.N (.N (.N (.N (.N (.N (.L 183) (.L 172)) (.N (.L 137) (.L 195))) (.N (.N (.L 142) (.L 155)) (.N (.L 33) (.L 199)))) (.N (.N (.N (.L 19) (.L 75)) (.N (.L 202) (.L 2))) (.N (.N (.L 174) (.L 49)) (.N (.L 185) (.L 198))))) (.N (.N (.N (.N (.L 208) (.L 209)) (.N (.L 87) (.L 10))) (.N (.N (.L 83) (.L 57)) (.N (.L 214) (.L 53)))) (.N (.N (.N (.L 24) (.L 193)) (.N (.L 218) (.L 129))) (.N (.N (.L 220) (.L 221)) (.N (.L 222) (.L 31)))))) (.N (.N (.N (.N (.N (.L 170) (.L 225)) (.N (.L 127) (.L 206))) (.N (.N (.L 228) (.L 145)) (.N (.L 77) (.L 93)))) (.N (.N (.N (.L 232) (.L 98)) (.N (.L 78) (.L 235))) (.E))) (.E))))) (.E)
private def ti9 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 66) (.L 146)) (.N (.L 203) (.L 30))) (.N (.N (.L 106) (.L 114)) (.N (.L 142) (.L 107)))) (.N (.N (.N (.L 50) (.L 21)) (.N (.L 211) (.L 110))) (.N (.N (.L 135) (.L 91)) (.N (.L 99) (.L 57))))) (.N (.N (.N (.N (.L 28) (.L 143)) (.N (.L 67) (.L 200))) (.N (.N (.L 161) (.L 171)) (.N (.L 181) (.L 35)))) (.N (.N (.N (.L 216) (.L 70)) (.N (.L 53) (.L 111))) (.N (.N (.L 148) (.L 80)) (.N (.L 123) (.L 223)))))) (.N (.N (.N (.N (.N (.L 77) (.L 198)) (.N (.L 130) (.L 86))) (.N (.N (.L 48) (.L 17)) (.N (.L 164) (.L 108)))) (.N (.N (.N (.L 40) (.L 134)) (.N (.L 69) (.L 145))) (.N (.N (.L 74) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 120) (.L 205)) (.N (.L 65) (.L 159))) (.N (.N (.L 112) (.L 215)) (.N (.L 75) (.L 121)))) (.N (.N (.N (.L 23) (.L 213)) (.N (.L 19) (.L 59))) (.N (.N (.L 117) (.L 61)) (.N (.L 155) (.L 93))))))) (.N (.N (.N (.N (.N (.N (.L 169) (.L 98)) (.N (.L 147) (.L 172))) (.N (.N (.L 173) (.L 84)) (.N (.L 100) (.L 185)))) (.N (.N (.N (.L 154) (.L 79)) (.N (.L 126) (.L 201))) (.N (.N (.L 76) (.L 230)) (.N (.L 234) (.L 73))))) (.N (.N (.N (.N (.L 8) (.L 124)) (.N (.L 82) (.L 212))) (.N (.N (.L 90) (.L 85)) (.N (.L 182) (.L 210)))) (.N (.N (.N (.L 175) (.L 89)) (.N (.L 105) (.L 16))) (.N (.N (.L 92) (.L 231)) (.N (.L 136) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 233) (.L 183))) (.N (.N (.L 133) (.L 83)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 150)) (.N (.L 43) (.L 131))) (.N (.N (.L 132) (.L 109)) (.N (.L 119) (.L 168))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 25) (.L 64))) (.N (.N (.L 116) (.L 42)) (.N (.L 118) (.L 149)))) (.N (.N (.N (.L 6) (.L 7)) (.N (.L 122) (.L 180))) (.N (.N (.L 88) (.L 125)) (.N (.L 177) (.L 226)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 158) (.L 219)) (.N (.L 137) (.L 140))) (.N (.N (.L 156) (.L 4)) (.N (.L 29) (.L 12)))) (.N (.N (.N (.L 13) (.L 194)) (.N (.L 138) (.L 139))) (.N (.N (.L 188) (.L 141)) (.N (.L 196) (.L 56))))) (.N (.N (.N (.N (.L 189) (.L 229)) (.N (.L 170) (.L 72))) (.N (.N (.L 163) (.L 11)) (.N (.L 162) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 184) (.L 197))) (.N (.N (.L 0) (.L 157)) (.N (.L 186) (.L 54)))))) (.N (.N (.N (.N (.N (.L 160) (.L 71)) (.N (.L 9) (.L 94))) (.N (.N (.L 44) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 27) (.L 115)) (.N (.L 224) (.L 174))) (.N (.N (.L 193) (.L 26)) (.N (.L 204) (.L 127))))) (.N (.N (.N (.N (.L 176) (.L 3)) (.N (.L 178) (.L 179))) (.N (.N (.L 39) (.L 22)) (.N (.L 38) (.L 192)))) (.N (.N (.N (.L 34) (.L 206)) (.N (.L 18) (.L 187))) (.N (.N (.L 191) (.L 144)) (.N (.L 190) (.L 32))))))) (.N (.N (.N (.N (.N (.N (.L 15) (.L 217)) (.N (.L 5) (.L 195))) (.N (.N (.L 55) (.L 62)) (.N (.L 207) (.L 199)))) (.N (.N (.N (.L 68) (.L 81)) (.N (.L 202) (.L 101))) (.N (.N (.L 51) (.L 31)) (.N (.L 227) (.L 33))))) (.N (.N (.N (.N (.L 208) (.L 209)) (.N (.L 87) (.L 37))) (.N (.N (.L 14) (.L 36)) (.N (.L 214) (.L 60)))) (.N (.N (.N (.L 63) (.L 1)) (.N (.L 218) (.L 129))) (.N (.N (.L 220) (.L 221)) (.N (.L 222) (.L 49)))))) (.N (.N (.N (.N (.N (.L 41) (.L 225)) (.N (.L 10) (.L 2))) (.N (.N (.L 228) (.L 58)) (.N (.L 128) (.L 24)))) (.N (.N (.N (.L 232) (.L 20)) (.N (.L 78) (.L 235))) (.E))) (.E))))) (.E)
private def tf10 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 258) (.L 217)) (.N (.L 227) (.L 177))) (.N (.N (.L 133) (.L 194)) (.N (.L 240) (.L 121)))) (.N (.N (.N (.L 260) (.L 162)) (.N (.L 226) (.L 149))) (.N (.N (.L 135) (.L 136)) (.N (.L 212) (.L 192))))) (.N (.N (.N (.N (.L 91) (.L 37)) (.N (.L 186) (.L 58))) (.N (.N (.L 233) (.L 249)) (.N (.L 181) (.L 56)))) (.N (.N (.N (.L 231) (.L 259)) (.N (.L 173) (.L 168))) (.N (.N (.L 244) (.L 134)) (.N (.L 3) (.L 205)))))) (.N (.N (.N (.N (.N (.L 245) (.L 207)) (.N (.L 184) (.L 23))) (.N (.N (.L 252) (.L 211)) (.N (.L 182) (.L 180)))) (.N (.N (.N (.L 40) (.L 224)) (.N (.L 117) (.L 106))) (.N (.N (.L 164) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 246) (.L 223)) (.N (.L 8) (.L 243))) (.N (.N (.L 247) (.L 26)) (.N (.L 159) (.L 196)))) (.N (.N (.N (.L 143) (.L 15)) (.N (.L 238) (.L 59))) (.N (.N (.L 215) (.L 61)) (.N (.L 197) (.L 216))))))) (.N (.N (.N (.N (.N (.N (.L 115) (.L 50)) (.N (.L 0) (.L 250))) (.N (.N (.L 236) (.L 42)) (.N (.L 25) (.L 161)))) (.N (.N (.N (.L 147) (.L 79)) (.N (.L 44) (.L 54))) (.N (.N (.L 76) (.L 257)) (.N (.L 234) (.L 73))))) (.N (.N (.N (.N (.L 29) (.L 201)) (.N (.L 82) (.L 101))) (.N (.N (.L 69) (.L 85)) (.N (.L 35) (.L 210)))) (.N (.N (.N (.L 124) (.L 89)) (.N (.L 84) (.L 13))) (.N (.N (.L 92) (.L 63)) (.N (.L 163) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 65) (.L 14))) (.N (.N (.L 70) (.L 203)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 90)) (.N (.L 4) (.L 7))) (.N (.N (.L 39) (.L 109)) (.N (.L 11) (.L 27))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 5) (.L 169))) (.N (.N (.L 116) (.L 60)) (.N (.L 118) (.L 110)))) (.N (.N (.N (.L 48) (.L 55)) (.N (.L 122) (.L 237))) (.N (.N (.L 81) (.L 125)) (.N (.L 74) (.L 175)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 230) (.L 219)) (.N (.L 34) (.L 107))) (.N (.N (.L 108) (.L 100)) (.N (.L 41) (.L 12)))) (.N (.N (.N (.L 94) (.L 130)) (.N (.L 138) (.L 139))) (.N (.N (.L 131) (.L 141)) (.N (.L 6) (.L 17))))) (.N (.N (.N (.N (.L 189) (.L 43)) (.N (.L 1) (.L 66))) (.N (.N (.L 28) (.L 119)) (.N (.L 105) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 72) (.L 62))) (.N (.N (.L 132) (.L 157)) (.N (.L 128) (.L 51)))))) (.N (.N (.N (.N (.N (.L 160) (.L 20)) (.N (.L 150) (.L 148))) (.N (.N (.L 38) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 111) (.L 64)) (.N (.L 146) (.L 21))) (.N (.N (.L 67) (.L 68)) (.N (.L 171) (.L 88))))) (.N (.N (.N (.N (.L 176) (.L 126)) (.N (.L 178) (.L 179))) (.N (.N (.L 123) (.L 22)) (.N (.L 86) (.L 99)))) (.N (.N (.N (.L 154) (.L 71)) (.N (.L 158) (.L 187))) (.N (.N (.L 140) (.L 144)) (.N (.L 190) (.L 188))))))) (.N (.N (.N (.N (.N (.N (.L 183) (.L 172)) (.N (.L 137) (.L 195))) (.N (.N (.L 142) (.L 155)) (.N (.L 33) (.L 199)))) (.N (.N (.N (.L 19) (.L 75)) (.N (.L 202) (.L 2))) (.N (.N (.L 174) (.L 49)) (.N (.L 254) (.L 198))))) (.N (.N (.N (.N (.L 208) (.L 209)) (.N (.L 87) (.L 10))) (.N (.N (.L 83) (.L 57)) (.N (.L 214) (.L 53)))) (.N (.N (.N (.L 24) (.L 193)) (.N (.L 218) (.L 129))) (.N (.N (.L 220) (.L 221)) (.N (.L 222) (.L 31)))))) (.N (.N (.N (.N (.N (.L 170) (.L 225)) (.N (.L 127) (.L 206))) (.N (.N (.L 228) (.L 145)) (.N (.L 77) (.L 93)))) (.N (.N (.N (.L 232) (.L 98)) (.N (.L 78) (.L 235))) (.N (.N (.L 200) (.L 30)) (.N (.L 229) (.L 239))))) (.N (.N (.N (.N (.L 120) (.L 16)) (.N (.L 242) (.L 204))) (.N (.N (.L 241) (.L 191)) (.N (.L 36) (.L 112)))) (.N (.N (.N (.L 248) (.L 9)) (.N (.L 18) (.L 251))) (.N (.N (.L 213) (.L 253)) (.N (.L 185) (.L 255))))))))) (.N (.N (.N (.N (.N (.N (.N (.N (.L 256) (.L 32)) (.N (.L 156) (.L 114))) (.N (.N (.L 80) (.E)) (.E))) (.E)) (.E)) (.E)) (.E)) (.E))
private def ti10 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 66) (.L 146)) (.N (.L 203) (.L 30))) (.N (.N (.L 106) (.L 114)) (.N (.L 142) (.L 107)))) (.N (.N (.N (.L 50) (.L 249)) (.N (.L 211) (.L 110))) (.N (.N (.L 135) (.L 91)) (.N (.L 99) (.L 57))))) (.N (.N (.N (.N (.L 241) (.L 143)) (.N (.L 250) (.L 200))) (.N (.N (.L 161) (.L 171)) (.N (.L 181) (.L 35)))) (.N (.N (.N (.L 216) (.L 70)) (.N (.L 53) (.L 111))) (.N (.N (.L 148) (.L 80)) (.N (.L 237) (.L 223)))))) (.N (.N (.N (.N (.N (.L 257) (.L 198)) (.N (.L 130) (.L 86))) (.N (.N (.L 246) (.L 17)) (.N (.L 164) (.L 108)))) (.N (.N (.N (.L 40) (.L 134)) (.N (.L 69) (.L 145))) (.N (.N (.L 74) (.L 45)) (.N (.L 46) (.L 47))))) (.N (.N (.N (.N (.L 120) (.L 205)) (.N (.L 65) (.L 159))) (.N (.N (.L 112) (.L 215)) (.N (.L 75) (.L 121)))) (.N (.N (.N (.L 23) (.L 213)) (.N (.L 19) (.L 59))) (.N (.N (.L 117) (.L 61)) (.N (.L 155) (.L 93))))))) (.N (.N (.N (.N (.N (.N (.L 169) (.L 98)) (.N (.L 147) (.L 172))) (.N (.N (.L 173) (.L 84)) (.N (.L 100) (.L 185)))) (.N (.N (.N (.L 154) (.L 79)) (.N (.L 126) (.L 201))) (.N (.N (.L 76) (.L 230)) (.N (.L 234) (.L 73))))) (.N (.N (.N (.N (.L 260) (.L 124)) (.N (.L 82) (.L 212))) (.N (.N (.L 90) (.L 85)) (.N (.L 182) (.L 210)))) (.N (.N (.N (.L 175) (.L 89)) (.N (.L 105) (.L 16))) (.N (.N (.L 92) (.L 231)) (.N (.L 136) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 233) (.L 183))) (.N (.N (.L 133) (.L 83)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 150)) (.N (.L 43) (.L 131))) (.N (.N (.L 132) (.L 109)) (.N (.L 119) (.L 168))))) (.N (.N (.N (.N (.L 247) (.L 113)) (.N (.L 259) (.L 64))) (.N (.N (.L 116) (.L 42)) (.N (.L 118) (.L 149)))) (.N (.N (.N (.L 240) (.L 7)) (.N (.L 122) (.L 180))) (.N (.N (.L 88) (.L 125)) (.N (.L 177) (.L 226)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 158) (.L 219)) (.N (.L 137) (.L 140))) (.N (.N (.L 156) (.L 4)) (.N (.L 29) (.L 12)))) (.N (.N (.N (.L 13) (.L 194)) (.N (.L 138) (.L 139))) (.N (.N (.L 188) (.L 141)) (.N (.L 196) (.L 56))))) (.N (.N (.N (.N (.L 189) (.L 229)) (.N (.L 170) (.L 72))) (.N (.N (.L 163) (.L 11)) (.N (.L 162) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 184) (.L 197))) (.N (.N (.L 258) (.L 157)) (.N (.L 186) (.L 54)))))) (.N (.N (.N (.N (.N (.L 160) (.L 71)) (.N (.L 9) (.L 94))) (.N (.N (.L 44) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 27) (.L 115)) (.N (.L 224) (.L 174))) (.N (.N (.L 193) (.L 26)) (.N (.L 204) (.L 127))))) (.N (.N (.N (.N (.L 176) (.L 3)) (.N (.L 178) (.L 179))) (.N (.N (.L 39) (.L 22)) (.N (.L 38) (.L 192)))) (.N (.N (.N (.L 34) (.L 254)) (.N (.L 18) (.L 187))) (.N (.N (.L 191) (.L 144)) (.N (.L 190) (.L 245))))))) (.N (.N (.N (.N (.N (.N (.L 15) (.L 217)) (.N (.L 5) (.L 195))) (.N (.N (.L 55) (.L 62)) (.N (.L 207) (.L 199)))) (.N (.N (.N (.L 236) (.L 81)) (.N (.L 202) (.L 101))) (.N (.N (.L 243) (.L 31)) (.N (.L 227) (.L 33))))) (.N (.N (.N (.N (.L 208) (.L 209)) (.N (.L 87) (.L 37))) (.N (.N (.L 14) (.L 252)) (.N (.L 214) (.L 60)))) (.N (.N (.N (.L 63) (.L 1)) (.N (.L 218) (.L 129))) (.N (.N (.L 220) (.L 221)) (.N (.L 222) (.L 49)))))) (.N (.N (.N (.N (.N (.L 41) (.L 225)) (.N (.L 10) (.L 2))) (.N (.N (.L 228) (.L 238)) (.N (.L 128) (.L 24)))) (.N (.N (.N (.L 232) (.L 20)) (.N (.L 78) (.L 235))) (.N (.N (.L 68) (.L 123)) (.N (.L 58) (.L 239))))) (.N (.N (.N (.N (.L 6) (.L 244)) (.N (.L 242) (.L 51))) (.N (.N (.L 28) (.L 32)) (.N (.L 48) (.L 52)))) (.N (.N (.N (.L 248) (.L 21)) (.N (.L 67) (.L 251))) (.N (.N (.L 36) (.L 253)) (.N (.L 206) (.L 255))))))))) (.N (.N (.N (.N (.N (.N (.N (.N (.L 256) (.L 77)) (.N (.L 0) (.L 25))) (.N (.N (.L 8) (.E)) (.E))) (.E)) (.E)) (.E)) (.E)) (.E))
private def tf11 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 282) (.L 217)) (.N (.L 266) (.L 177))) (.N (.N (.L 133) (.L 194)) (.N (.L 240) (.L 283)))) (.N (.N (.N (.L 272) (.L 285)) (.N (.L 226) (.L 149))) (.N (.N (.L 135) (.L 136)) (.N (.L 269) (.L 192))))) (.N (.N (.N (.N (.L 91) (.L 37)) (.N (.L 186) (.L 58))) (.N (.N (.L 233) (.L 249)) (.N (.L 181) (.L 56)))) (.N (.N (.N (.L 231) (.L 259)) (.N (.L 173) (.L 168))) (.N (.N (.L 268) (.L 134)) (.N (.L 273) (.L 205)))))) (.N (.N (.N (.N (.N (.L 245) (.L 207)) (.N (.L 184) (.L 263))) (.N (.N (.L 252) (.L 211)) (.N (.L 182) (.L 261)))) (.N (.N (.N (.L 40) (.L 224)) (.N (.L 117) (.L 106))) (.N (.N (.L 164) (.L 45)) (.N (.L 280) (.L 47))))) (.N (.N (.N (.N (.L 246) (.L 223)) (.N (.L 8) (.L 276))) (.N (.N (.L 247) (.L 26)) (.N (.L 159) (.L 196)))) (.N (.N (.N (.L 143) (.L 15)) (.N (.L 238) (.L 59))) (.N (.N (.L 215) (.L 61)) (.N (.L 197) (.L 216))))))) (.N (.N (.N (.N (.N (.N (.L 115) (.L 50)) (.N (.L 0) (.L 250))) (.N (.N (.L 236) (.L 42)) (.N (.L 25) (.L 161)))) (.N (.N (.N (.L 147) (.L 79)) (.N (.L 44) (.L 54))) (.N (.N (.L 76) (.L 257)) (.N (.L 234) (.L 274))))) (.N (.N (.N (.N (.L 29) (.L 201)) (.N (.L 82) (.L 275))) (.N (.N (.L 264) (.L 85)) (.N (.L 35) (.L 210)))) (.N (.N (.N (.L 124) (.L 89)) (.N (.L 84) (.L 13))) (.N (.N (.L 92) (.L 63)) (.N (.L 163) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 65) (.L 14))) (.N (.N (.L 70) (.L 203)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 90)) (.N (.L 4) (.L 7))) (.N (.N (.L 39) (.L 109)) (.N (.L 11) (.L 27))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 5) (.L 169))) (.N (.N (.L 116) (.L 60)) (.N (.L 118) (.L 110)))) (.N (.N (.N (.L 48) (.L 55)) (.N (.L 122) (.L 237))) (.N (.N (.L 81) (.L 125)) (.N (.L 74) (.L 175)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 230) (.L 219)) (.N (.L 34) (.L 107))) (.N (.N (.L 108) (.L 262)) (.N (.L 41) (.L 12)))) (.N (.N (.N (.L 94) (.L 130)) (.N (.L 138) (.L 139))) (.N (.N (.L 131) (.L 141)) (.N (.L 6) (.L 17))))) (.N (.N (.N (.N (.L 189) (.L 43)) (.N (.L 1) (.L 66))) (.N (.N (.L 28) (.L 119)) (.N (.L 105) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 72) (.L 62))) (.N (.N (.L 132) (.L 157)) (.N (.L 128) (.L 51)))))) (.N (.N (.N (.N (.N (.L 160) (.L 20)) (.N (.L 150) (.L 148))) (.N (.N (.L 38) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 111) (.L 64)) (.N (.L 146) (.L 21))) (.N (.N (.L 67) (.L 68)) (.N (.L 171) (.L 88))))) (.N (.N (.N (.N (.L 176) (.L 126)) (.N (.L 178) (.L 179))) (.N (.N (.L 123) (.L 22)) (.N (.L 86) (.L 99)))) (.N (.N (.N (.L 154) (.L 71)) (.N (.L 158) (.L 187))) (.N (.N (.L 140) (.L 144)) (.N (.L 190) (.L 188))))))) (.N (.N (.N (.N (.N (.N (.L 183) (.L 172)) (.N (.L 137) (.L 195))) (.N (.N (.L 142) (.L 155)) (.N (.L 33) (.L 199)))) (.N (.N (.N (.L 19) (.L 75)) (.N (.L 202) (.L 2))) (.N (.N (.L 174) (.L 49)) (.N (.L 254) (.L 198))))) (.N (.N (.N (.N (.L 208) (.L 209)) (.N (.L 87) (.L 10))) (.N (.N (.L 83) (.L 57)) (.N (.L 214) (.L 53)))) (.N (.N (.N (.L 24) (.L 193)) (.N (.L 218) (.L 129))) (.N (.N (.L 220) (.L 221)) (.N (.L 222) (.L 31)))))) (.N (.N (.N (.N (.N (.L 170) (.L 225)) (.N (.L 127) (.L 206))) (.N (.N (.L 228) (.L 145)) (.N (.L 77) (.L 93)))) (.N (.N (.N (.L 232) (.L 98)) (.N (.L 78) (.L 235))) (.N (.N (.L 200) (.L 30)) (.N (.L 229) (.L 239))))) (.N (.N (.N (.N (.L 120) (.L 16)) (.N (.L 242) (.L 204))) (.N (.N (.L 241) (.L 191)) (.N (.L 36) (.L 112)))) (.N (.N (.N (.L 248) (.L 9)) (.N (.L 18) (.L 251))) (.N (.N (.L 213) (.L 253)) (.N (.L 185) (.L 255))))))))) (.N (.N (.N (.N (.N (.N (.N (.N (.L 256) (.L 32)) (.N (.L 156) (.L 114))) (.N (.N (.L 80) (.L 180)) (.N (.L 100) (.L 23)))) (.N (.N (.N (.L 69) (.L 265)) (.N (.L 227) (.L 162))) (.N (.N (.L 244) (.L 212)) (.N (.L 270) (.L 271))))) (.N (.N (.N (.N (.L 260) (.L 3)) (.N (.L 73) (.L 101))) (.N (.N (.L 243) (.L 277)) (.N (.L 278) (.L 279)))) (.N (.N (.N (.L 46) (.L 281)) (.N (.L 258) (.L 121))) (.N (.N (.L 284) (.L 267)) (.E))))) (.E)) (.E)) (.E))
private def ti11 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 66) (.L 146)) (.N (.L 203) (.L 273))) (.N (.N (.L 106) (.L 114)) (.N (.L 142) (.L 107)))) (.N (.N (.N (.L 50) (.L 249)) (.N (.L 211) (.L 110))) (.N (.N (.L 135) (.L 91)) (.N (.L 99) (.L 57))))) (.N (.N (.N (.N (.L 241) (.L 143)) (.N (.L 250) (.L 200))) (.N (.N (.L 161) (.L 171)) (.N (.L 181) (.L 263)))) (.N (.N (.N (.L 216) (.L 70)) (.N (.L 53) (.L 111))) (.N (.N (.L 148) (.L 80)) (.N (.L 237) (.L 223)))))) (.N (.N (.N (.N (.N (.L 257) (.L 198)) (.N (.L 130) (.L 86))) (.N (.N (.L 246) (.L 17)) (.N (.L 164) (.L 108)))) (.N (.N (.N (.L 40) (.L 134)) (.N (.L 69) (.L 145))) (.N (.N (.L 74) (.L 45)) (.N (.L 280) (.L 47))))) (.N (.N (.N (.N (.L 120) (.L 205)) (.N (.L 65) (.L 159))) (.N (.N (.L 112) (.L 215)) (.N (.L 75) (.L 121)))) (.N (.N (.N (.L 23) (.L 213)) (.N (.L 19) (.L 59))) (.N (.N (.L 117) (.L 61)) (.N (.L 155) (.L 93))))))) (.N (.N (.N (.N (.N (.N (.L 169) (.L 98)) (.N (.L 147) (.L 172))) (.N (.N (.L 173) (.L 264)) (.N (.L 100) (.L 185)))) (.N (.N (.N (.L 154) (.L 274)) (.N (.L 126) (.L 201))) (.N (.N (.L 76) (.L 230)) (.N (.L 234) (.L 73))))) (.N (.N (.N (.N (.L 260) (.L 124)) (.N (.L 82) (.L 212))) (.N (.N (.L 90) (.L 85)) (.N (.L 182) (.L 210)))) (.N (.N (.N (.L 175) (.L 89)) (.N (.L 105) (.L 16))) (.N (.N (.L 92) (.L 231)) (.N (.L 136) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 233) (.L 183))) (.N (.N (.L 262) (.L 275)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 150)) (.N (.L 43) (.L 131))) (.N (.N (.L 132) (.L 109)) (.N (.L 119) (.L 168))))) (.N (.N (.N (.N (.L 247) (.L 113)) (.N (.L 259) (.L 64))) (.N (.N (.L 116) (.L 42)) (.N (.L 118) (.L 149)))) (.N (.N (.N (.L 240) (.L 283)) (.N (.L 122) (.L 180))) (.N (.N (.L 88) (.L 125)) (.N (.L 177) (.L 226)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 158) (.L 219)) (.N (.L 137) (.L 140))) (.N (.N (.L 156) (.L 4)) (.N (.L 29) (.L 12)))) (.N (.N (.N (.L 13) (.L 194)) (.N (.L 138) (.L 139))) (.N (.N (.L 188) (.L 141)) (.N (.L 196) (.L 56))))) (.N (.N (.N (.N (.L 189) (.L 229)) (.N (.L 170) (.L 72))) (.N (.N (.L 163) (.L 11)) (.N (.L 162) (.L 151)))) (.N (.N (.N (.L 152) (.L 153)) (.N (.L 184) (.L 197))) (.N (.N (.L 258) (.L 157)) (.N (.L 186) (.L 54)))))) (.N (.N (.N (.N (.N (.L 160) (.L 71)) (.N (.L 267) (.L 94))) (.N (.N (.L 44) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 27) (.L 115)) (.N (.L 224) (.L 174))) (.N (.N (.L 193) (.L 26)) (.N (.L 204) (.L 127))))) (.N (.N (.N (.N (.L 176) (.L 3)) (.N (.L 178) (.L 179))) (.N (.N (.L 261) (.L 22)) (.N (.L 38) (.L 192)))) (.N (.N (.N (.L 34) (.L 254)) (.N (.L 18) (.L 187))) (.N (.N (.L 191) (.L 144)) (.N (.L 190) (.L 245))))))) (.N (.N (.N (.N (.N (.N (.L 15) (.L 217)) (.N (.L 5) (.L 195))) (.N (.N (.L 55) (.L 62)) (.N (.L 207) (.L 199)))) (.N (.N (.N (.L 236) (.L 81)) (.N (.L 202) (.L 101))) (.N (.N (.L 243) (.L 31)) (.N (.L 227) (.L 33))))) (.N (.N (.N (.N (.L 208) (.L 209)) (.N (.L 87) (.L 37))) (.N (.N (.L 269) (.L 252)) (.N (.L 214) (.L 60)))) (.N (.N (.N (.L 63) (.L 1)) (.N (.L 218) (.L 129))) (.N (.N (.L 220) (.L 221)) (.N (.L 222) (.L 49)))))) (.N (.N (.N (.N (.N (.L 41) (.L 225)) (.N (.L 10) (.L 266))) (.N (.N (.L 228) (.L 238)) (.N (.L 128) (.L 24)))) (.N (.N (.N (.L 232) (.L 20)) (.N (.L 78) (.L 235))) (.N (.N (.L 68) (.L 123)) (.N (.L 58) (.L 239))))) (.N (.N (.N (.N (.L 6) (.L 244)) (.N (.L 242) (.L 276))) (.N (.N (.L 268) (.L 32)) (.N (.L 48) (.L 52)))) (.N (.N (.N (.L 248) (.L 21)) (.N (.L 67) (.L 251))) (.N (.N (.L 36) (.L 253)) (.N (.L 206) (.L 255))))))))) (.N (.N (.N (.N (.N (.N (.N (.N (.L 256) (.L 77)) (.N (.L 282) (.L 25))) (.N (.N (.L 272) (.L 39)) (.N (.L 133) (.L 35)))) (.N (.N (.N (.L 84) (.L 265)) (.N (.L 2) (.L 285))) (.N (.N (.L 28) (.L 14)) (.N (.L 270) (.L 271))))) (.N (.N (.N (.N (.L 8) (.L 30)) (.N (.L 79) (.L 83))) (.N (.N (.L 51) (.L 277)) (.N (.L 278) (.L 279)))) (.N (.N (.N (.L 46) (.L 281)) (.N (.L 0) (.L 7))) (.N (.N (.L 284) (.L 9)) (.E))))) (.E)) (.E)) (.E))
private def tf12 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 282) (.L 295)) (.N (.L 266) (.L 177))) (.N (.N (.L 298) (.L 299)) (.N (.L 294) (.L 283)))) (.N (.N (.N (.L 302) (.L 306)) (.N (.L 292) (.L 149))) (.N (.N (.L 135) (.L 301)) (.N (.L 290) (.L 192))))) (.N (.N (.N (.N (.L 91) (.L 308)) (.N (.L 186) (.L 58))) (.N (.N (.L 233) (.L 249)) (.N (.L 181) (.L 56)))) (.N (.N (.N (.L 231) (.L 259)) (.N (.L 173) (.L 288))) (.N (.N (.L 268) (.L 134)) (.N (.L 273) (.L 205)))))) (.N (.N (.N (.N (.N (.L 245) (.L 207)) (.N (.L 184) (.L 263))) (.N (.N (.L 252) (.L 211)) (.N (.L 182) (.L 261)))) (.N (.N (.N (.L 40) (.L 224)) (.N (.L 117) (.L 106))) (.N (.N (.L 164) (.L 45)) (.N (.L 289) (.L 47))))) (.N (.N (.N (.N (.L 303) (.L 223)) (.N (.L 8) (.L 276))) (.N (.N (.L 247) (.L 26)) (.N (.L 159) (.L 196)))) (.N (.N (.N (.L 143) (.L 15)) (.N (.L 238) (.L 59))) (.N (.N (.L 215) (.L 61)) (.N (.L 197) (.L 216))))))) (.N (.N (.N (.N (.N (.N (.L 115) (.L 50)) (.N (.L 0) (.L 250))) (.N (.N (.L 296) (.L 297)) (.N (.L 25) (.L 161)))) (.N (.N (.N (.L 147) (.L 79)) (.N (.L 44) (.L 54))) (.N (.N (.L 310) (.L 257)) (.N (.L 234) (.L 274))))) (.N (.N (.N (.N (.L 29) (.L 201)) (.N (.L 82) (.L 275))) (.N (.N (.L 264) (.L 85)) (.N (.L 35) (.L 210)))) (.N (.N (.N (.L 124) (.L 89)) (.N (.L 84) (.L 13))) (.N (.N (.L 92) (.L 63)) (.N (.L 163) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 65) (.L 14))) (.N (.N (.L 70) (.L 203)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 90)) (.N (.L 4) (.L 7))) (.N (.N (.L 39) (.L 109)) (.N (.L 11) (.L 27))))) (.N (.N (.N (.N (.L 52) (.L 113)) (.N (.L 5) (.L 169))) (.N (.N (.L 116) (.L 60)) (.N (.L 307) (.L 110)))) (.N (.N (.N (.L 48) (.L 55)) (.N (.L 122) (.L 237))) (.N (.N (.L 81) (.L 125)) (.N (.L 74) (.L 175)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 230) (.L 219)) (.N (.L 34) (.L 107))) (.N (.N (.L 108) (.L 262)) (.N (.L 41) (.L 12)))) (.N (.N (.N (.L 94) (.L 130)) (.N (.L 138) (.L 139))) (.N (.N (.L 131) (.L 141)) (.N (.L 6) (.L 17))))) (.N (.N (.N (.N (.L 189) (.L 43)) (.N (.L 1) (.L 66))) (.N (.N (.L 28) (.L 119)) (.N (.L 105) (.L 151)))) (.N (.N (.N (.L 152) (.L 309)) (.N (.L 72) (.L 62))) (.N (.N (.L 132) (.L 157)) (.N (.L 128) (.L 51)))))) (.N (.N (.N (.N (.N (.L 160) (.L 20)) (.N (.L 150) (.L 148))) (.N (.N (.L 38) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 111) (.L 64)) (.N (.L 146) (.L 21))) (.N (.N (.L 67) (.L 68)) (.N (.L 171) (.L 88))))) (.N (.N (.N (.N (.L 176) (.L 126)) (.N (.L 178) (.L 305))) (.N (.N (.L 123) (.L 22)) (.N (.L 86) (.L 99)))) (.N (.N (.N (.L 154) (.L 71)) (.N (.L 158) (.L 187))) (.N (.N (.L 140) (.L 144)) (.N (.L 190) (.L 188))))))) (.N (.N (.N (.N (.N (.N (.L 183) (.L 172)) (.N (.L 137) (.L 195))) (.N (.N (.L 142) (.L 155)) (.N (.L 33) (.L 199)))) (.N (.N (.N (.L 19) (.L 75)) (.N (.L 202) (.L 2))) (.N (.N (.L 174) (.L 49)) (.N (.L 254) (.L 198))))) (.N (.N (.N (.N (.L 208) (.L 209)) (.N (.L 87) (.L 10))) (.N (.N (.L 83) (.L 57)) (.N (.L 214) (.L 53)))) (.N (.N (.N (.L 24) (.L 193)) (.N (.L 218) (.L 129))) (.N (.N (.L 220) (.L 221)) (.N (.L 222) (.L 31)))))) (.N (.N (.N (.N (.N (.L 170) (.L 225)) (.N (.L 127) (.L 206))) (.N (.N (.L 228) (.L 145)) (.N (.L 77) (.L 93)))) (.N (.N (.N (.L 232) (.L 98)) (.N (.L 78) (.L 235))) (.N (.N (.L 200) (.L 30)) (.N (.L 229) (.L 239))))) (.N (.N (.N (.N (.L 120) (.L 16)) (.N (.L 287) (.L 204))) (.N (.N (.L 241) (.L 191)) (.N (.L 36) (.L 112)))) (.N (.N (.N (.L 248) (.L 9)) (.N (.L 18) (.L 251))) (.N (.N (.L 213) (.L 253)) (.N (.L 185) (.L 255))))))))) (.N (.N (.N (.N (.N (.N (.N (.N (.L 256) (.L 32)) (.N (.L 156) (.L 114))) (.N (.N (.L 80) (.L 180)) (.N (.L 100) (.L 23)))) (.N (.N (.N (.L 69) (.L 265)) (.N (.L 227) (.L 162))) (.N (.N (.L 244) (.L 212)) (.N (.L 270) (.L 271))))) (.N (.N (.N (.N (.L 260) (.L 3)) (.N (.L 73) (.L 101))) (.N (.N (.L 243) (.L 277)) (.N (.L 278) (.L 279)))) (.N (.N (.N (.L 46) (.L 281)) (.N (.L 258) (.L 121))) (.N (.N (.L 284) (.L 267)) (.N (.L 286) (.L 242)))))) (.N (.N (.N (.N (.N (.L 168) (.L 280)) (.N (.L 269) (.L 291))) (.N (.N (.L 226) (.L 293)) (.N (.L 240) (.L 217)))) (.N (.N (.N (.L 236) (.L 42)) (.N (.L 133) (.L 194))) (.N (.N (.L 300) (.L 136)) (.N (.L 272) (.L 246))))) (.N (.N (.N (.N (.L 304) (.L 179)) (.N (.L 285) (.L 118))) (.N (.N (.L 37) (.L 153)) (.N (.L 76) (.E)))) (.E)))) (.E)) (.E))
private def ti12 : BTree := .N (.N (.N (.N (.N (.N (.N (.N (.N (.L 66) (.L 146)) (.N (.L 203) (.L 273))) (.N (.N (.L 106) (.L 114)) (.N (.L 142) (.L 107)))) (.N (.N (.N (.L 50) (.L 249)) (.N (.L 211) (.L 110))) (.N (.N (.L 135) (.L 91)) (.N (.L 99) (.L 57))))) (.N (.N (.N (.N (.L 241) (.L 143)) (.N (.L 250) (.L 200))) (.N (.N (.L 161) (.L 171)) (.N (.L 181) (.L 263)))) (.N (.N (.N (.L 216) (.L 70)) (.N (.L 53) (.L 111))) (.N (.N (.L 148) (.L 80)) (.N (.L 237) (.L 223)))))) (.N (.N (.N (.N (.N (.L 257) (.L 198)) (.N (.L 130) (.L 86))) (.N (.N (.L 246) (.L 308)) (.N (.L 164) (.L 108)))) (.N (.N (.N (.L 40) (.L 134)) (.N (.L 297) (.L 145))) (.N (.N (.L 74) (.L 45)) (.N (.L 280) (.L 47))))) (.N (.N (.N (.N (.L 120) (.L 205)) (.N (.L 65) (.L 159))) (.N (.N (.L 112) (.L 215)) (.N (.L 75) (.L 121)))) (.N (.N (.N (.L 23) (.L 213)) (.N (.L 19) (.L 59))) (.N (.N (.L 117) (.L 61)) (.N (.L 155) (.L 93))))))) (.N (.N (.N (.N (.N (.N (.L 169) (.L 98)) (.N (.L 147) (.L 172))) (.N (.N (.L 173) (.L 264)) (.N (.L 100) (.L 185)))) (.N (.N (.N (.L 154) (.L 274)) (.N (.L 126) (.L 201))) (.N (.N (.L 310) (.L 230)) (.N (.L 234) (.L 73))))) (.N (.N (.N (.N (.L 260) (.L 124)) (.N (.L 82) (.L 212))) (.N (.N (.L 90) (.L 85)) (.N (.L 182) (.L 210)))) (.N (.N (.N (.L 175) (.L 89)) (.N (.L 105) (.L 16))) (.N (.N (.L 92) (.L 231)) (.N (.L 136) (.L 95)))))) (.N (.N (.N (.N (.N (.L 96) (.L 97)) (.N (.L 233) (.L 183))) (.N (.N (.L 262) (.L 275)) (.N (.L 102) (.L 103)))) (.N (.N (.N (.L 104) (.L 150)) (.N (.L 43) (.L 131))) (.N (.N (.L 132) (.L 109)) (.N (.L 119) (.L 168))))) (.N (.N (.N (.N (.L 247) (.L 113)) (.N (.L 259) (.L 64))) (.N (.N (.L 116) (.L 42)) (.N (.L 307) (.L 149)))) (.N (.N (.N (.L 240) (.L 283)) (.N (.L 122) (.L 180))) (.N (.N (.L 88) (.L 125)) (.N (.L 177) (.L 226)))))))) (.N (.N (.N (.N (.N (.N (.N (.L 158) (.L 219)) (.N (.L 137) (.L 140))) (.N (.N (.L 156) (.L 298)) (.N (.L 29) (.L 12)))) (.N (.N (.N (.L 301) (.L 194)) (.N (.L 138) (.L 139))) (.N (.N (.L 188) (.L 141)) (.N (.L 196) (.L 56))))) (.N (.N (.N (.N (.L 189) (.L 229)) (.N (.L 170) (.L 72))) (.N (.N (.L 163) (.L 11)) (.N (.L 162) (.L 151)))) (.N (.N (.N (.L 152) (.L 309)) (.N (.L 184) (.L 197))) (.N (.N (.L 258) (.L 157)) (.N (.L 186) (.L 54)))))) (.N (.N (.N (.N (.N (.L 160) (.L 71)) (.N (.L 267) (.L 94))) (.N (.N (.L 44) (.L 165)) (.N (.L 166) (.L 167)))) (.N (.N (.N (.L 288) (.L 115)) (.N (.L 224) (.L 174))) (.N (.N (.L 193) (.L 26)) (.N (.L 204) (.L 127))))) (.N (.N (.N (.N (.L 176) (.L 3)) (.N (.L 178) (.L 305))) (.N (.N (.L 261) (.L 22)) (.N (.L 38) (.L 192)))) (.N (.N (.N (.L 34) (.L 254)) (.N (.L 18) (.L 187))) (.N (.N (.L 191) (.L 144)) (.N (.L 190) (.L 245))))))) (.N (.N (.N (.N (.N (.N (.L 15) (.L 217)) (.N (.L 299) (.L 195))) (.N (.N (.L 55) (.L 62)) (.N (.L 207) (.L 199)))) (.N (.N (.N (.L 236) (.L 81)) (.N (.L 202) (.L 101))) (.N (.N (.L 243) (.L 31)) (.N (.L 227) (.L 33))))) (.N (.N (.N (.N (.L 208) (.L 209)) (.N (.L 87) (.L 37))) (.N (.N (.L 269) (.L 252)) (.N (.L 214) (.L 60)))) (.N (.N (.N (.L 63) (.L 295)) (.N (.L 218) (.L 129))) (.N (.N (.L 220) (.L 221)) (.N (.L 222) (.L 49)))))) (.N (.N (.N (.N (.N (.L 41) (.L 225)) (.N (.L 292) (.L 266))) (.N (.N (.L 228) (.L 238)) (.N (.L 128) (.L 24)))) (.N (.N (.N (.L 232) (.L 20)) (.N (.L 78) (.L 235))) (.N (.N (.L 296) (.L 123)) (.N (.L 58) (.L 239))))) (.N (.N (.N (.N (.L 294) (.L 244)) (.N (.L 287) (.L 276))) (.N (.N (.L 268) (.L 32)) (.N (.L 303) (.L 52)))) (.N (.N (.N (.L 248) (.L 21)) (.N (.L 67) (.L 251))) (.N (.N (.L 36) (.L 253)) (.N (.L 206) (.L 255))))))))) (.N (.N (.N (.N (.N (.N (.N (.N (.L 256) (.L 77)) (.N (.L 282) (.L 25))) (.N (.N (.L 272) (.L 39)) (.N (.L 133) (.L 35)))) (.N (.N (.N (.L 84) (.L 265)) (.N (.L 2) (.L 285))) (.N (.N (.L 28) (.L 290)) (.N (.L 270) (.L 271))))) (.N (.N (.N (.N (.L 302) (.L 30)) (.N (.L 79) (.L 83))) (.N (.N (.L 51) (.L 277)) (.N (.L 278) (.L 279)))) (.N (.N (.N (.L 289) (.L 281)) (.N (.L 0) (.L 7))) (.N (.N (.L 284) (.L 306)) (.N (.L 286) (.L 242)))))) (.N (.N (.N (.N (.N (.L 27) (.L 46)) (.N (.L 14) (.L 291))) (.N (.N (.L 10) (.L 293)) (.N (.L 6) (.L 1)))) (.N (.N (.N (.L 68) (.L 69)) (.N (.L 4) (.L 5))) (.N (.N (.L 300) (.L 13)) (.N (.L 8) (.L 48))))) (.N (.N (.N (.N (.L 304) (.L 179)) (.N (.L 9) (.L 118))) (.N (.N (.L 17) (.L 153)) (.N (.L 76) (.E)))) (.E)))) (.E)) (.E))

private def chunk0 : List StepData := [.s0, .s0, .s0, .s2 0 6, .s1 6, .s1 13, .s1 3, .s0, .s1 5, .s0, .s2 4 10, .s0, .s1 3, .s0, .s1 4, .s1 5, .s0, .s1 13, .s1 8, .s1 0, .s0, .s2 1 18, .s0, .s1 25, .s1 3]
private def delta0 : List (ℕ × ℕ) := [(35, 3), (34, 25), (1, 18), (32, 1), (30, 0), (29, 8), (28, 13), (26, 5), (25, 4), (23, 3), (4, 10), (21, 4), (19, 5), (17, 3), (16, 13), (15, 6), (0, 6), (14, 0)]
private def chunk1 : List StepData := [.s1 6, .s2 2 17, .s1 3, .s1 0, .s0, .s1 29, .s1 9, .s1 19, .s1 3, .s0, .s0, .s0, .s1 6, .s1 31, .s1 2, .s1 10, .s0, .s1 5, .s1 10, .s1 7, .s1 23, .s1 36, .s1 19, .s0, .s2 5 42]
private def delta1 : List (ℕ × ℕ) := [(5, 42), (60, 5), (58, 19), (57, 36), (56, 23), (55, 7), (54, 10), (53, 5), (51, 10), (50, 2), (49, 31), (48, 6), (44, 3), (43, 19), (42, 9), (41, 29), (39, 0), (38, 3), (2, 17), (37, 2), (36, 6)]
private def chunk2 : List StepData := [.s0, .s0, .s1 24, .s0, .s2 2 20, .s1 34, .s1 1, .s1 26, .s1 9, .s1 4, .s1 2, .s1 34, .s0, .s1 3, .s1 10, .s0, .s1 18, .s0, .s1 73, .s1 8, .s1 10, .s0, .s1 14, .s1 9, .s0]
private def delta2 : List (ℕ × ℕ) := [(84, 9), (83, 14), (81, 10), (80, 8), (79, 73), (77, 18), (75, 10), (74, 3), (72, 34), (71, 2), (70, 4), (69, 9), (68, 26), (67, 1), (66, 34), (2, 20), (65, 2), (63, 24)]
private def chunk3 : List StepData := [.s1 38, .s0, .s1 10, .s0, .s1 9, .s1 16, .s0, .s1 24, .s1 13, .s0, .s0, .s0, .s1 20, .s1 15, .s1 4, .s1 83, .s0, .s0, .s0, .s1 9, .s1 43, .s1 32, .s1 0, .s0, .s1 11]
private def delta3 : List (ℕ × ℕ) := [(110, 11), (108, 0), (107, 32), (106, 43), (105, 9), (101, 83), (100, 4), (99, 15), (98, 20), (94, 13), (93, 24), (91, 16), (90, 9), (88, 10), (86, 38)]
private def chunk4 : List StepData := [.s1 27, .s1 52, .s0, .s2 5 25, .s1 64, .s0, .s1 42, .s0, .s1 11, .s1 6, .s1 7, .s0, .s1 39, .s1 88, .s0, .s1 3, .s1 10, .s1 18, .s0, .s1 5, .s1 32, .s1 0, .s1 4, .s1 29, .s1 12]
private def delta4 : List (ℕ × ℕ) := [(135, 12), (134, 29), (133, 4), (132, 0), (131, 32), (130, 5), (128, 18), (127, 10), (126, 3), (124, 88), (123, 39), (121, 7), (120, 6), (119, 11), (117, 42), (115, 64), (5, 25), (114, 5), (112, 52), (111, 27)]
private def chunk5 : List StepData := [.s1 13, .s1 5, .s0, .s0, .s1 32, .s0, .s1 55, .s1 56, .s0, .s1 58, .s1 41, .s1 72, .s1 94, .s1 11, .s1 9, .s0, .s0, .s0, .s1 34, .s1 62, .s1 0, .s0, .s1 18, .s1 54, .s0]
private def delta5 : List (ℕ × ℕ) := [(159, 54), (158, 18), (156, 0), (155, 62), (154, 34), (150, 9), (149, 11), (148, 94), (147, 72), (146, 41), (145, 58), (143, 56), (142, 55), (140, 32), (137, 5), (136, 13)]
private def chunk6 : List StepData := [.s1 71, .s1 9, .s1 94, .s1 44, .s0, .s0, .s0, .s1 27, .s1 115, .s1 41, .s1 51, .s1 1, .s1 26, .s1 51, .s1 127, .s0, .s1 3, .s0, .s0, .s1 39, .s1 22, .s1 38, .s1 15, .s1 34, .s1 2]
private def delta6 : List (ℕ × ℕ) := [(185, 2), (184, 34), (183, 15), (182, 38), (181, 22), (180, 39), (177, 3), (175, 127), (174, 51), (173, 26), (172, 1), (171, 51), (170, 41), (169, 115), (168, 27), (164, 44), (163, 94), (162, 9), (161, 71)]
private def chunk7 : List StepData := [.s1 18, .s0, .s1 32, .s1 144, .s0, .s1 32, .s1 15, .s1 1, .s1 5, .s0, .s1 55, .s1 62, .s1 33, .s0, .s1 68, .s1 81, .s0, .s1 101, .s1 51, .s1 31, .s1 2, .s1 33, .s0, .s0, .s1 87]
private def delta7 : List (ℕ × ℕ) := [(210, 87), (207, 33), (206, 2), (205, 31), (204, 51), (203, 101), (201, 81), (200, 68), (198, 33), (197, 62), (196, 55), (194, 5), (193, 1), (192, 15), (191, 32), (189, 144), (188, 32), (186, 18)]
private def chunk8 : List StepData := [.s1 37, .s1 14, .s1 36, .s0, .s1 60, .s1 63, .s1 1, .s0, .s1 129, .s0, .s0, .s0, .s1 49, .s1 41, .s0, .s1 10, .s1 2, .s0, .s1 58, .s1 128, .s1 24, .s0, .s1 20, .s1 78, .s0]
private def delta8 : List (ℕ × ℕ) := [(234, 78), (233, 20), (231, 24), (230, 128), (229, 58), (227, 2), (226, 10), (224, 41), (223, 49), (219, 129), (217, 1), (216, 63), (215, 60), (213, 36), (212, 14), (211, 37)]
private def chunk9 : List StepData := [.s1 68, .s1 123, .s1 58, .s0, .s1 6, .s1 28, .s0, .s1 51, .s1 28, .s1 32, .s1 48, .s1 52, .s0, .s1 21, .s1 67, .s0, .s1 36, .s0, .s1 206, .s0, .s0, .s1 77, .s1 0, .s1 25, .s1 8]
private def delta9 : List (ℕ × ℕ) := [(260, 8), (259, 25), (258, 0), (257, 77), (254, 206), (252, 36), (250, 67), (249, 21), (247, 52), (246, 48), (245, 32), (244, 28), (243, 51), (241, 28), (240, 6), (238, 58), (237, 123), (236, 68)]
private def chunk10 : List StepData := [.s1 39, .s1 133, .s1 35, .s1 84, .s0, .s1 2, .s1 9, .s1 28, .s1 14, .s0, .s0, .s1 8, .s1 30, .s1 79, .s1 83, .s1 51, .s0, .s0, .s0, .s1 46, .s0, .s1 0, .s1 7, .s0, .s1 9]
private def delta10 : List (ℕ × ℕ) := [(285, 9), (283, 7), (282, 0), (280, 46), (276, 51), (275, 83), (274, 79), (273, 30), (272, 8), (269, 14), (268, 28), (267, 9), (266, 2), (264, 84), (263, 35), (262, 133), (261, 39)]
private def chunk11 : List StepData := [.s0, .s1 242, .s1 27, .s1 46, .s1 14, .s0, .s1 10, .s0, .s1 6, .s1 1, .s1 68, .s1 69, .s1 4, .s1 5, .s0, .s1 13, .s1 8, .s1 48, .s0, .s1 179, .s1 9, .s1 118, .s1 17, .s1 153, .s1 76]
private def delta11 : List (ℕ × ℕ) := [(310, 76), (309, 153), (308, 17), (307, 118), (306, 9), (305, 179), (303, 48), (302, 8), (301, 13), (299, 5), (298, 4), (297, 69), (296, 68), (295, 1), (294, 6), (292, 10), (290, 14), (289, 46), (288, 27), (287, 242)]

private lemma invL0_ok : checkPow2 9 0 (fun x => ti0.get 9 (tf0.get 9 x) == x) = true := by decide
private lemma invR0_ok : checkPow2 9 0 (fun x => tf0.get 9 (ti0.get 9 x) == x) = true := by decide
private lemma fix0_ok : checkPow2 9 0 (fun x => x < 11 || tf0.get 9 x == x) = true := by decide
private lemma equiv0_ok : PermOk 11 tf0 ti0 := permOk_of_checks invL0_ok invR0_ok fix0_ok
private lemma base_primes_ok :
    checkPow2 9 0 (fun x => !(x < 11) || isPrimeQuad (2 * x + 1) (2 * tf0.get 9 x + 2)) = true := by
  decide
private lemma good0 : GoodState 11 tf0 ti0 [] :=
  ⟨equiv0_ok, by simp, fun i hi => primes_of_check base_primes_ok i hi⟩

private lemma check0_ok : checkAll (tf0.get 9) 11 [] chunk0 = true := by decide
private lemma len0 : chunk0.length = 25 := rfl
private lemma invL1_ok : checkPow2 9 0 (fun x => ti1.get 9 (tf1.get 9 x) == x) = true := by decide
private lemma invR1_ok : checkPow2 9 0 (fun x => tf1.get 9 (ti1.get 9 x) == x) = true := by decide
private lemma fix1_ok : checkPow2 9 0 (fun x => x < 36 || tf1.get 9 x == x) = true := by decide
private lemma equiv1_ok : PermOk 36 tf1 ti1 := permOk_of_checks invL1_ok invR1_ok fix1_ok
private lemma eq1_ok : checkPow2 9 0 (fun x => tf1.get 9 x == tf0.get 9 (applyPairsRev delta0 x)) = true := by decide
private lemma advance0 : applyStepPairs 11 [] chunk0 = delta0 := rfl
private lemma good1 : GoodState 36 tf1 ti1 [] :=
  goodState_transfer (by omega) equiv1_ok eq1_ok
    (advance0 ▸ goodState_checkAll chunk0 11 good0 check0_ok)
private lemma check1_ok : checkAll (tf1.get 9) 36 [] chunk1 = true := by decide
private lemma len1 : chunk1.length = 25 := rfl
private lemma invL2_ok : checkPow2 9 0 (fun x => ti2.get 9 (tf2.get 9 x) == x) = true := by decide
private lemma invR2_ok : checkPow2 9 0 (fun x => tf2.get 9 (ti2.get 9 x) == x) = true := by decide
private lemma fix2_ok : checkPow2 9 0 (fun x => x < 61 || tf2.get 9 x == x) = true := by decide
private lemma equiv2_ok : PermOk 61 tf2 ti2 := permOk_of_checks invL2_ok invR2_ok fix2_ok
private lemma eq2_ok : checkPow2 9 0 (fun x => tf2.get 9 x == tf1.get 9 (applyPairsRev delta1 x)) = true := by decide
private lemma advance1 : applyStepPairs 36 [] chunk1 = delta1 := rfl
private lemma good2 : GoodState 61 tf2 ti2 [] :=
  goodState_transfer (by omega) equiv2_ok eq2_ok
    (advance1 ▸ goodState_checkAll chunk1 36 good1 check1_ok)
private lemma check2_ok : checkAll (tf2.get 9) 61 [] chunk2 = true := by decide
private lemma len2 : chunk2.length = 25 := rfl
private lemma invL3_ok : checkPow2 9 0 (fun x => ti3.get 9 (tf3.get 9 x) == x) = true := by decide
private lemma invR3_ok : checkPow2 9 0 (fun x => tf3.get 9 (ti3.get 9 x) == x) = true := by decide
private lemma fix3_ok : checkPow2 9 0 (fun x => x < 86 || tf3.get 9 x == x) = true := by decide
private lemma equiv3_ok : PermOk 86 tf3 ti3 := permOk_of_checks invL3_ok invR3_ok fix3_ok
private lemma eq3_ok : checkPow2 9 0 (fun x => tf3.get 9 x == tf2.get 9 (applyPairsRev delta2 x)) = true := by decide
private lemma advance2 : applyStepPairs 61 [] chunk2 = delta2 := rfl
private lemma good3 : GoodState 86 tf3 ti3 [] :=
  goodState_transfer (by omega) equiv3_ok eq3_ok
    (advance2 ▸ goodState_checkAll chunk2 61 good2 check2_ok)
private lemma check3_ok : checkAll (tf3.get 9) 86 [] chunk3 = true := by decide
private lemma len3 : chunk3.length = 25 := rfl
private lemma invL4_ok : checkPow2 9 0 (fun x => ti4.get 9 (tf4.get 9 x) == x) = true := by decide
private lemma invR4_ok : checkPow2 9 0 (fun x => tf4.get 9 (ti4.get 9 x) == x) = true := by decide
private lemma fix4_ok : checkPow2 9 0 (fun x => x < 111 || tf4.get 9 x == x) = true := by decide
private lemma equiv4_ok : PermOk 111 tf4 ti4 := permOk_of_checks invL4_ok invR4_ok fix4_ok
private lemma eq4_ok : checkPow2 9 0 (fun x => tf4.get 9 x == tf3.get 9 (applyPairsRev delta3 x)) = true := by decide
private lemma advance3 : applyStepPairs 86 [] chunk3 = delta3 := rfl
private lemma good4 : GoodState 111 tf4 ti4 [] :=
  goodState_transfer (by omega) equiv4_ok eq4_ok
    (advance3 ▸ goodState_checkAll chunk3 86 good3 check3_ok)
private lemma check4_ok : checkAll (tf4.get 9) 111 [] chunk4 = true := by decide
private lemma len4 : chunk4.length = 25 := rfl
private lemma invL5_ok : checkPow2 9 0 (fun x => ti5.get 9 (tf5.get 9 x) == x) = true := by decide
private lemma invR5_ok : checkPow2 9 0 (fun x => tf5.get 9 (ti5.get 9 x) == x) = true := by decide
private lemma fix5_ok : checkPow2 9 0 (fun x => x < 136 || tf5.get 9 x == x) = true := by decide
private lemma equiv5_ok : PermOk 136 tf5 ti5 := permOk_of_checks invL5_ok invR5_ok fix5_ok
private lemma eq5_ok : checkPow2 9 0 (fun x => tf5.get 9 x == tf4.get 9 (applyPairsRev delta4 x)) = true := by decide
private lemma advance4 : applyStepPairs 111 [] chunk4 = delta4 := rfl
private lemma good5 : GoodState 136 tf5 ti5 [] :=
  goodState_transfer (by omega) equiv5_ok eq5_ok
    (advance4 ▸ goodState_checkAll chunk4 111 good4 check4_ok)
private lemma check5_ok : checkAll (tf5.get 9) 136 [] chunk5 = true := by decide
private lemma len5 : chunk5.length = 25 := rfl
private lemma invL6_ok : checkPow2 9 0 (fun x => ti6.get 9 (tf6.get 9 x) == x) = true := by decide
private lemma invR6_ok : checkPow2 9 0 (fun x => tf6.get 9 (ti6.get 9 x) == x) = true := by decide
private lemma fix6_ok : checkPow2 9 0 (fun x => x < 161 || tf6.get 9 x == x) = true := by decide
private lemma equiv6_ok : PermOk 161 tf6 ti6 := permOk_of_checks invL6_ok invR6_ok fix6_ok
private lemma eq6_ok : checkPow2 9 0 (fun x => tf6.get 9 x == tf5.get 9 (applyPairsRev delta5 x)) = true := by decide
private lemma advance5 : applyStepPairs 136 [] chunk5 = delta5 := rfl
private lemma good6 : GoodState 161 tf6 ti6 [] :=
  goodState_transfer (by omega) equiv6_ok eq6_ok
    (advance5 ▸ goodState_checkAll chunk5 136 good5 check5_ok)
private lemma check6_ok : checkAll (tf6.get 9) 161 [] chunk6 = true := by decide
private lemma len6 : chunk6.length = 25 := rfl
private lemma invL7_ok : checkPow2 9 0 (fun x => ti7.get 9 (tf7.get 9 x) == x) = true := by decide
private lemma invR7_ok : checkPow2 9 0 (fun x => tf7.get 9 (ti7.get 9 x) == x) = true := by decide
private lemma fix7_ok : checkPow2 9 0 (fun x => x < 186 || tf7.get 9 x == x) = true := by decide
private lemma equiv7_ok : PermOk 186 tf7 ti7 := permOk_of_checks invL7_ok invR7_ok fix7_ok
private lemma eq7_ok : checkPow2 9 0 (fun x => tf7.get 9 x == tf6.get 9 (applyPairsRev delta6 x)) = true := by decide
private lemma advance6 : applyStepPairs 161 [] chunk6 = delta6 := rfl
private lemma good7 : GoodState 186 tf7 ti7 [] :=
  goodState_transfer (by omega) equiv7_ok eq7_ok
    (advance6 ▸ goodState_checkAll chunk6 161 good6 check6_ok)
private lemma check7_ok : checkAll (tf7.get 9) 186 [] chunk7 = true := by decide
private lemma len7 : chunk7.length = 25 := rfl
private lemma invL8_ok : checkPow2 9 0 (fun x => ti8.get 9 (tf8.get 9 x) == x) = true := by decide
private lemma invR8_ok : checkPow2 9 0 (fun x => tf8.get 9 (ti8.get 9 x) == x) = true := by decide
private lemma fix8_ok : checkPow2 9 0 (fun x => x < 211 || tf8.get 9 x == x) = true := by decide
private lemma equiv8_ok : PermOk 211 tf8 ti8 := permOk_of_checks invL8_ok invR8_ok fix8_ok
private lemma eq8_ok : checkPow2 9 0 (fun x => tf8.get 9 x == tf7.get 9 (applyPairsRev delta7 x)) = true := by decide
private lemma advance7 : applyStepPairs 186 [] chunk7 = delta7 := rfl
private lemma good8 : GoodState 211 tf8 ti8 [] :=
  goodState_transfer (by omega) equiv8_ok eq8_ok
    (advance7 ▸ goodState_checkAll chunk7 186 good7 check7_ok)
private lemma check8_ok : checkAll (tf8.get 9) 211 [] chunk8 = true := by decide
private lemma len8 : chunk8.length = 25 := rfl
private lemma invL9_ok : checkPow2 9 0 (fun x => ti9.get 9 (tf9.get 9 x) == x) = true := by decide
private lemma invR9_ok : checkPow2 9 0 (fun x => tf9.get 9 (ti9.get 9 x) == x) = true := by decide
private lemma fix9_ok : checkPow2 9 0 (fun x => x < 236 || tf9.get 9 x == x) = true := by decide
private lemma equiv9_ok : PermOk 236 tf9 ti9 := permOk_of_checks invL9_ok invR9_ok fix9_ok
private lemma eq9_ok : checkPow2 9 0 (fun x => tf9.get 9 x == tf8.get 9 (applyPairsRev delta8 x)) = true := by decide
private lemma advance8 : applyStepPairs 211 [] chunk8 = delta8 := rfl
private lemma good9 : GoodState 236 tf9 ti9 [] :=
  goodState_transfer (by omega) equiv9_ok eq9_ok
    (advance8 ▸ goodState_checkAll chunk8 211 good8 check8_ok)
private lemma check9_ok : checkAll (tf9.get 9) 236 [] chunk9 = true := by decide
private lemma len9 : chunk9.length = 25 := rfl
private lemma invL10_ok : checkPow2 9 0 (fun x => ti10.get 9 (tf10.get 9 x) == x) = true := by decide
private lemma invR10_ok : checkPow2 9 0 (fun x => tf10.get 9 (ti10.get 9 x) == x) = true := by decide
private lemma fix10_ok : checkPow2 9 0 (fun x => x < 261 || tf10.get 9 x == x) = true := by decide
private lemma equiv10_ok : PermOk 261 tf10 ti10 := permOk_of_checks invL10_ok invR10_ok fix10_ok
private lemma eq10_ok : checkPow2 9 0 (fun x => tf10.get 9 x == tf9.get 9 (applyPairsRev delta9 x)) = true := by decide
private lemma advance9 : applyStepPairs 236 [] chunk9 = delta9 := rfl
private lemma good10 : GoodState 261 tf10 ti10 [] :=
  goodState_transfer (by omega) equiv10_ok eq10_ok
    (advance9 ▸ goodState_checkAll chunk9 236 good9 check9_ok)
private lemma check10_ok : checkAll (tf10.get 9) 261 [] chunk10 = true := by decide
private lemma len10 : chunk10.length = 25 := rfl
private lemma invL11_ok : checkPow2 9 0 (fun x => ti11.get 9 (tf11.get 9 x) == x) = true := by decide
private lemma invR11_ok : checkPow2 9 0 (fun x => tf11.get 9 (ti11.get 9 x) == x) = true := by decide
private lemma fix11_ok : checkPow2 9 0 (fun x => x < 286 || tf11.get 9 x == x) = true := by decide
private lemma equiv11_ok : PermOk 286 tf11 ti11 := permOk_of_checks invL11_ok invR11_ok fix11_ok
private lemma eq11_ok : checkPow2 9 0 (fun x => tf11.get 9 x == tf10.get 9 (applyPairsRev delta10 x)) = true := by decide
private lemma advance10 : applyStepPairs 261 [] chunk10 = delta10 := rfl
private lemma good11 : GoodState 286 tf11 ti11 [] :=
  goodState_transfer (by omega) equiv11_ok eq11_ok
    (advance10 ▸ goodState_checkAll chunk10 261 good10 check10_ok)
private lemma check11_ok : checkAll (tf11.get 9) 286 [] chunk11 = true := by decide
private lemma len11 : chunk11.length = 25 := rfl

end OMA.S_oeis_a321610.H2H1H1Proof

open OMA.S_oeis_a321610.H2H1H1Proof in
theorem OMA.solution : OMA.R_oeis_a321610_R1_H2_R1_H1_R1.H1 := by
  intro m hlo hhi
  by_cases h0 : m ≤ 36
  · exact target_of_checkAll chunk0 11 good0 check0_ok m (by omega) (by rw [len0]; omega)
  ·
    by_cases h1 : m ≤ 61
    · exact target_of_checkAll chunk1 36 good1 check1_ok m (by omega) (by rw [len1]; omega)
    ·
      by_cases h2 : m ≤ 86
      · exact target_of_checkAll chunk2 61 good2 check2_ok m (by omega) (by rw [len2]; omega)
      ·
        by_cases h3 : m ≤ 111
        · exact target_of_checkAll chunk3 86 good3 check3_ok m (by omega) (by rw [len3]; omega)
        ·
          by_cases h4 : m ≤ 136
          · exact target_of_checkAll chunk4 111 good4 check4_ok m (by omega) (by rw [len4]; omega)
          ·
            by_cases h5 : m ≤ 161
            · exact target_of_checkAll chunk5 136 good5 check5_ok m (by omega) (by rw [len5]; omega)
            ·
              by_cases h6 : m ≤ 186
              · exact target_of_checkAll chunk6 161 good6 check6_ok m (by omega) (by rw [len6]; omega)
              ·
                by_cases h7 : m ≤ 211
                · exact target_of_checkAll chunk7 186 good7 check7_ok m (by omega) (by rw [len7]; omega)
                ·
                  by_cases h8 : m ≤ 236
                  · exact target_of_checkAll chunk8 211 good8 check8_ok m (by omega) (by rw [len8]; omega)
                  ·
                    by_cases h9 : m ≤ 261
                    · exact target_of_checkAll chunk9 236 good9 check9_ok m (by omega) (by rw [len9]; omega)
                    ·
                      by_cases h10 : m ≤ 286
                      · exact target_of_checkAll chunk10 261 good10 check10_ok m (by omega) (by rw [len10]; omega)
                      ·
                        exact target_of_checkAll chunk11 286 good11 check11_ok m (by omega) (by rw [len11]; omega)
