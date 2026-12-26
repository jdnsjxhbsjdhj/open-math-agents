import OMAReductions.R_mo_470571_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Kernel-checked proof of mo-470571.R1.H3.R1.H1:
-- Every even n with 1000 < n <= 5000 satisfies 2 * (n^4 + 1) <= J (n^4 + 1).

namespace OMA.P_mo_470571_R1_H3_R1_H1
open OMA.S_mo_470571

private def powModAux (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    match Nat.beq exp 0 with
    | true => acc
    | false =>
      let acc' :=
        match Nat.beq (exp % 2) 1 with
        | true => (acc * base) % M
        | false => acc
      powModAux M fuel ((base * base) % M) (exp / 2) acc'

private lemma powModAux_lt (M : ℕ) (hM : 0 < M) :
    ∀ fuel base exp acc, acc < M → powModAux M fuel base exp acc < M
  | 0, _, _, _, hacc => hacc
  | fuel + 1, base, exp, acc, hacc => by
    simp only [powModAux]
    cases Nat.beq exp 0
    · apply powModAux_lt M hM fuel
      cases Nat.beq (exp % 2) 1
      · exact hacc
      · exact Nat.mod_lt _ hM
    · exact hacc

private lemma powModAux_mod (M : ℕ) :
    ∀ fuel base exp acc, exp < 2 ^ fuel →
      powModAux M fuel base exp acc % M = (acc * base ^ exp) % M
  | 0, base, exp, acc, hexp => by
    have h0 : exp = 0 := by omega
    subst h0
    simp [powModAux]
  | fuel + 1, base, exp, acc, hexp => by
    simp only [powModAux]
    cases hzero : Nat.beq exp 0
    · have hhalf : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hexp
        omega
      rw [powModAux_mod M fuel ((base * base) % M) (exp / 2) _ hhalf]
      have hsq : ((base * base) % M) ^ (exp / 2) % M = base ^ (2 * (exp / 2)) % M := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      cases hodd : Nat.beq (exp % 2) 1
      · have hmod0 : exp % 2 = 0 := by
          have hne : exp % 2 ≠ 1 := by
            intro h
            rw [h] at hodd
            exact Bool.noConfusion hodd
          omega
        have hexp_eq : 2 * (exp / 2) = exp := by omega
        calc
          (acc * ((base * base) % M) ^ (exp / 2)) % M
              = ((acc % M) * (((base * base) % M) ^ (exp / 2) % M)) % M := by rw [Nat.mul_mod]
          _ = ((acc % M) * (base ^ (2 * (exp / 2)) % M)) % M := by rw [hsq]
          _ = (acc * base ^ (2 * (exp / 2))) % M := by rw [← Nat.mul_mod]
          _ = (acc * base ^ exp) % M := by rw [hexp_eq]
      · have hmod1 : exp % 2 = 1 := Nat.eq_of_beq_eq_true hodd
        have hexp_eq : 2 * (exp / 2) + 1 = exp := by omega
        calc
          ((acc * base) % M * ((base * base) % M) ^ (exp / 2)) % M
              = ((((acc * base) % M) % M) * (((base * base) % M) ^ (exp / 2) % M)) % M := by
                  rw [Nat.mul_mod]
          _ = (((acc * base) % M) * (base ^ (2 * (exp / 2)) % M)) % M := by
                  rw [Nat.mod_mod, hsq]
          _ = ((acc * base) * base ^ (2 * (exp / 2))) % M := by rw [← Nat.mul_mod]
          _ = (acc * (base ^ (2 * (exp / 2)) * base)) % M := by ring_nf
          _ = (acc * base ^ (2 * (exp / 2) + 1)) % M := by rw [pow_succ]
          _ = (acc * base ^ exp) % M := by rw [hexp_eq]
    · have h0 : exp = 0 := Nat.eq_of_beq_eq_true hzero
      subst h0
      simp

private lemma powModAux_eq_mod (M base exp : ℕ) (hM : 1 < M) (hexp : exp < 2 ^ 50) :
    powModAux M 50 base exp 1 = base ^ exp % M := by
  have hlt : powModAux M 50 base exp 1 < M := powModAux_lt M (by omega) 50 base exp 1 hM
  have hmod := powModAux_mod M 50 base exp 1 hexp
  rw [Nat.mod_eq_of_lt hlt, one_mul] at hmod
  exact hmod

private def checkOne (k : ℕ) : Bool :=
  let n := 2 * k
  let n2 := n * n
  let e := n2 * n2
  let m := e + 1
  let M := m * m
  let r := powModAux M 50 2 e 1
  Nat.ble (2 * m + 1) r

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 =>
    match checkOne start with
    | true => checkRange (start + 1) len
    | false => false

private lemma checkRange_sound :
    ∀ len start, checkRange start len = true →
      ∀ k, start ≤ k → k < start + len → checkOne k = true
  | 0, start, _, k, hk1, hk2 => by omega
  | len + 1, start, h, k, hk1, hk2 => by
    simp only [checkRange] at h
    cases h1 : checkOne start
    · rw [h1] at h
      exact Bool.noConfusion h
    · rw [h1] at h
      by_cases heq : k = start
      · subst heq
        exact h1
      · exact checkRange_sound len (start + 1) h k (by omega) (by omega)

private lemma merge_range {s m e : ℕ}
    (h1 : ∀ k, s ≤ k → k < m → checkOne k = true)
    (h2 : ∀ k, m ≤ k → k < e → checkOne k = true) :
    ∀ k, s ≤ k → k < e → checkOne k = true := fun k hk1 hk2 =>
  if h : k < m then h1 k hk1 h else h2 k (by omega) hk2

private theorem chunk01 : checkRange 501 50 = true := by decide +kernel
private theorem chunk02 : checkRange 551 50 = true := by decide +kernel
private theorem chunk03 : checkRange 601 50 = true := by decide +kernel
private theorem chunk04 : checkRange 651 50 = true := by decide +kernel
private theorem chunk05 : checkRange 701 50 = true := by decide +kernel
private theorem chunk06 : checkRange 751 50 = true := by decide +kernel
private theorem chunk07 : checkRange 801 50 = true := by decide +kernel
private theorem chunk08 : checkRange 851 50 = true := by decide +kernel
private theorem chunk09 : checkRange 901 50 = true := by decide +kernel
private theorem chunk10 : checkRange 951 50 = true := by decide +kernel
private theorem chunk11 : checkRange 1001 50 = true := by decide +kernel
private theorem chunk12 : checkRange 1051 50 = true := by decide +kernel
private theorem chunk13 : checkRange 1101 50 = true := by decide +kernel
private theorem chunk14 : checkRange 1151 50 = true := by decide +kernel
private theorem chunk15 : checkRange 1201 50 = true := by decide +kernel
private theorem chunk16 : checkRange 1251 50 = true := by decide +kernel
private theorem chunk17 : checkRange 1301 50 = true := by decide +kernel
private theorem chunk18 : checkRange 1351 50 = true := by decide +kernel
private theorem chunk19 : checkRange 1401 50 = true := by decide +kernel
private theorem chunk20 : checkRange 1451 50 = true := by decide +kernel
private theorem chunk21 : checkRange 1501 50 = true := by decide +kernel
private theorem chunk22 : checkRange 1551 50 = true := by decide +kernel
private theorem chunk23 : checkRange 1601 50 = true := by decide +kernel
private theorem chunk24 : checkRange 1651 50 = true := by decide +kernel
private theorem chunk25 : checkRange 1701 50 = true := by decide +kernel
private theorem chunk26 : checkRange 1751 50 = true := by decide +kernel
private theorem chunk27 : checkRange 1801 50 = true := by decide +kernel
private theorem chunk28 : checkRange 1851 50 = true := by decide +kernel
private theorem chunk29 : checkRange 1901 50 = true := by decide +kernel
private theorem chunk30 : checkRange 1951 50 = true := by decide +kernel
private theorem chunk31 : checkRange 2001 50 = true := by decide +kernel
private theorem chunk32 : checkRange 2051 50 = true := by decide +kernel
private theorem chunk33 : checkRange 2101 50 = true := by decide +kernel
private theorem chunk34 : checkRange 2151 50 = true := by decide +kernel
private theorem chunk35 : checkRange 2201 50 = true := by decide +kernel
private theorem chunk36 : checkRange 2251 50 = true := by decide +kernel
private theorem chunk37 : checkRange 2301 50 = true := by decide +kernel
private theorem chunk38 : checkRange 2351 50 = true := by decide +kernel
private theorem chunk39 : checkRange 2401 50 = true := by decide +kernel
private theorem chunk40 : checkRange 2451 50 = true := by decide +kernel

private lemma range_501_1001 : ∀ k, 501 ≤ k → k < 1001 → checkOne k = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 50 501 chunk01) (checkRange_sound 50 551 chunk02))
      (merge_range (checkRange_sound 50 601 chunk03) (checkRange_sound 50 651 chunk04)))
    (merge_range
      (merge_range (checkRange_sound 50 701 chunk05)
        (merge_range (checkRange_sound 50 751 chunk06) (checkRange_sound 50 801 chunk07)))
      (merge_range (checkRange_sound 50 851 chunk08)
        (merge_range (checkRange_sound 50 901 chunk09) (checkRange_sound 50 951 chunk10))))

private lemma range_1001_1501 : ∀ k, 1001 ≤ k → k < 1501 → checkOne k = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 50 1001 chunk11) (checkRange_sound 50 1051 chunk12))
      (merge_range (checkRange_sound 50 1101 chunk13) (checkRange_sound 50 1151 chunk14)))
    (merge_range
      (merge_range (checkRange_sound 50 1201 chunk15)
        (merge_range (checkRange_sound 50 1251 chunk16) (checkRange_sound 50 1301 chunk17)))
      (merge_range (checkRange_sound 50 1351 chunk18)
        (merge_range (checkRange_sound 50 1401 chunk19) (checkRange_sound 50 1451 chunk20))))

private lemma range_1501_2001 : ∀ k, 1501 ≤ k → k < 2001 → checkOne k = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 50 1501 chunk21) (checkRange_sound 50 1551 chunk22))
      (merge_range (checkRange_sound 50 1601 chunk23) (checkRange_sound 50 1651 chunk24)))
    (merge_range
      (merge_range (checkRange_sound 50 1701 chunk25)
        (merge_range (checkRange_sound 50 1751 chunk26) (checkRange_sound 50 1801 chunk27)))
      (merge_range (checkRange_sound 50 1851 chunk28)
        (merge_range (checkRange_sound 50 1901 chunk29) (checkRange_sound 50 1951 chunk30))))

private lemma range_2001_2501 : ∀ k, 2001 ≤ k → k < 2501 → checkOne k = true :=
  merge_range
    (merge_range
      (merge_range (checkRange_sound 50 2001 chunk31) (checkRange_sound 50 2051 chunk32))
      (merge_range (checkRange_sound 50 2101 chunk33) (checkRange_sound 50 2151 chunk34)))
    (merge_range
      (merge_range (checkRange_sound 50 2201 chunk35)
        (merge_range (checkRange_sound 50 2251 chunk36) (checkRange_sound 50 2301 chunk37)))
      (merge_range (checkRange_sound 50 2351 chunk38)
        (merge_range (checkRange_sound 50 2401 chunk39) (checkRange_sound 50 2451 chunk40))))

private lemma checkOne_all (k : ℕ) (hk1 : 501 ≤ k) (hk2 : k ≤ 2500) : checkOne k = true :=
  merge_range (merge_range range_501_1001 range_1001_1501)
    (merge_range range_1501_2001 range_2001_2501) k hk1 (by omega)

private lemma mod_sub_one {a M : ℕ} (hM : 0 < M) (hpos : 0 < a % M) :
    (a - 1) % M = a % M - 1 := by
  have hlt : a % M < M := Nat.mod_lt a hM
  have hdiv : M * (a / M) + a % M = a := Nat.div_add_mod a M
  have hsub : a - 1 = M * (a / M) + (a % M - 1) := by omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem h1_main : OMA.R_mo_470571_R1_H3_R1.H1 := by
  intro n hn1 hn2 heven
  obtain ⟨k, hk⟩ := heven
  have hnk : n = 2 * k := by omega
  subst hnk
  have hk1 : 501 ≤ k := by omega
  have hk2 : k ≤ 2500 := by omega
  have hchk := checkOne_all k hk1 hk2
  simp only [checkOne] at hchk
  have heq_e : (2 * k * (2 * k)) * (2 * k * (2 * k)) = (2 * k) ^ 4 := by ring
  rw [heq_e] at hchk
  set e : ℕ := (2 * k) ^ 4
  set m : ℕ := e + 1
  set M : ℕ := m * m
  have hexp : e < 2 ^ 50 := by
    have h1 : 2 * k ≤ 5000 := by omega
    have h2 : (2 * k) ^ 4 ≤ 5000 ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : 5000 ^ 4 < 2 ^ 50 := by decide +kernel
    exact lt_of_le_of_lt h2 h3
  have hM : 1 < M := by
    have he1 : 1 ≤ e := by
      have : 2 ≤ 2 * k := by omega
      calc 1 ≤ 2 ^ 4 := by decide +kernel
        _ ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left this 4
    have hm2 : 2 ≤ m := by omega
    show 1 < m * m
    nlinarith
  have hpow : powModAux M 50 2 e 1 = 2 ^ e % M := powModAux_eq_mod M 2 e hM hexp
  rw [hpow] at hchk
  have hle : 2 * m + 1 ≤ 2 ^ e % M := Nat.le_of_ble_eq_true hchk
  have hpos : 0 < 2 ^ e % M := by omega
  have hJ : J m = (2 ^ e - 1) % M := by
    simp only [J, m, M, Nat.add_sub_cancel, sq]
  rw [hJ, mod_sub_one (by omega) hpos]
  omega

end OMA.P_mo_470571_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1.H1 :=
  OMA.P_mo_470571_R1_H3_R1_H1.h1_main
