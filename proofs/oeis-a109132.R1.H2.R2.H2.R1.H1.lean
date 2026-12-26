import OMAReductions.R_oeis_a109132_R1_H2_R2_H2_R1

-- Step oeis-a109132.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a109132.R1.H2.R2.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 700 < n → n ≤ 1000 → ¬ (n + 1).Prime → ¬ IsFactorialChenPrime (n.factorial + 1)

/-!
For each n in the finite interval, a checked proper divisor or base-two Fermat
witness proves that at least one of n! + 1 and n!/3 + 1 is composite.
-/
namespace ChenRange701To1000

-- Certificate checker adapted from @mjkang-estrella.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/761b5cc4b64d24435267b73120817b4982cc53d4/proofs/oeis-a109132.R1.H2.R2.H1.lean#L15-L113 (via LTS Wiki)

-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L6-L11 (via LTS Wiki)
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/8)
      (r^8*(a^(e%8))) % m
-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L12-L18 (via LTS Wiki)
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L19-L40 (via LTS Wiki)
theorem modPow_modEq (m a fuel e : Nat) (he : e < 8^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/8 < 8^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/8)
      have hr : r ≡ a^(e/8) [MOD m] := ih (e/8) hh
      simp only [modPow,if_neg he0]
      change (r^8*a^(e%8))%m ≡ a^e [MOD m]
      calc
        (r^8*a^(e%8))%m ≡ r^8*a^(e%8) [MOD m] := by simp [Nat.ModEq]
        _ ≡ (a^(e/8))^8*a^(e%8) [MOD m] :=
          (hr.pow 8).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_mul,← pow_add]
          have heq : e/8*8+e%8=e := by omega
          rw [heq]
-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L41-L45 (via LTS Wiki)
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 8^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

theorem composite (v d : ℕ) (h : 1 < d ∧ d < v ∧ v % d = 0) : ¬ v.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2.2) with h' | h' <;> omega

theorem fermat (v : ℕ) (h : 2 < v ∧ v - 1 < 8^2900 ∧ modPow v 2 2900 (v-1) ≠ 1) : ¬ v.Prime := by
  intro hp
  have hc : Nat.Coprime 2 v := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) h.1)).symm
  apply h.2.2
  rw [modPow_correct _ _ _ _ hp.pos h.2.1]
  have he : 2 ^ (v - 1) % v = 1 % v := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  exact he.trans
    (show 1 % v = 1 from Nat.mod_eq_of_lt hp.one_lt)

/-- Each entry gives the denominator (1 or 3) and a proper factor.
A zero in the factor column requests the base-two Fermat test instead. -/
def check (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k,d) :: rest =>
    let v := n.factorial / k + 1
    decide (k = 1 ∨ k = 3) &&
      (if d = 0 then decide (2 < v ∧ v - 1 < 8^2900 ∧ modPow v 2 2900 (v-1) ≠ 1)
       else decide (1 < d ∧ d < v ∧ v % d = 0)) &&
      check (n+1) rest

def Good (n : ℕ) := ¬ ((n.factorial + 1).Prime ∧ (n.factorial / 3 + 1).Prime)

theorem sound (n : ℕ) (xs : List (ℕ × ℕ)) (h : check n xs = true) :
    ∀ i, n ≤ i → i < n + xs.length → Good i := by
  induction xs generalizing n with
  | nil => simp only [List.length_nil]; intro i lo hi; omega
  | cons a xs ih =>
    obtain ⟨k,d⟩ := a
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i lo hi
    simp only [List.length_cons] at hi
    by_cases e : n = i
    · subst i
      have hn : ¬ (n.factorial / k + 1).Prime := by
        have ht := h.1.2
        split at ht
        · exact fermat _ (of_decide_eq_true ht)
        · exact composite _ d (of_decide_eq_true ht)
      intro hp
      rcases h.1.1 with rfl | rfl
      · rw [Nat.div_one] at hn
        exact hn hp.1
      · exact hn hp.2
    · exact ih (n+1) h.2 i (by omega) (by omega)

theorem block701 : ∀ n, 701 ≤ n → n < 721 → Good n :=
  sound 701 [
    (1, 103811), (1, 4421), (3, 0), (3, 0), (1, 1531), (3, 1193),
    (3, 6131), (1, 709), (3, 41879), (3, 0), (1, 1423), (1, 719),
    (3, 7933), (3, 753847), (3, 21859), (3, 0), (3, 0), (1, 719),
    (3, 0), (1, 2377)] (by decide +kernel)

theorem block721 : ∀ n, 721 ≤ n → n < 741 → Good n :=
  sound 721 [
    (1, 48487), (1, 5701), (3, 0), (3, 0), (1, 947), (1, 727),
    (3, 0), (3, 0), (3, 1373), (1, 13049), (3, 3727), (1, 733),
    (3, 7069), (3, 2459), (3, 0), (3, 3037), (3, 10163), (1, 739),
    (3, 392443), (3, 0)] (by decide +kernel)

theorem block741 : ∀ n, 741 ≤ n → n < 761 → Good n :=
  sound 741 [
    (1, 1753), (1, 743), (1, 1487), (3, 1481), (3, 53923), (3, 2579),
    (3, 17401), (3, 1193911), (3, 1451), (1, 751), (3, 0), (3, 103177),
    (3, 1553), (3, 20731), (1, 1511), (1, 757), (1, 2617), (1, 1050013),
    (3, 0), (1, 761)] (by decide +kernel)

theorem block761 : ∀ n, 761 ≤ n → n < 781 → Good n :=
  sound 761 [
    (1, 4099), (3, 2909), (1, 887), (3, 1153), (1, 7103), (1, 13033),
    (1, 16069), (1, 769), (1, 4993), (1, 1499), (3, 3761), (1, 773),
    (1, 1033), (1, 7541), (3, 1151), (3, 60773), (3, 829), (3, 0),
    (1, 6491), (3, 14401)] (by decide +kernel)

theorem block781 : ∀ n, 781 ≤ n → n < 801 → Good n :=
  sound 781 [
    (3, 1423), (1, 983), (1, 893603), (1, 91577), (1, 1571), (1, 787),
    (3, 0), (3, 1297), (1, 1579), (3, 1327), (1, 1583), (3, 0),
    (3, 752519), (3, 5059), (1, 1031), (1, 797), (3, 0), (3, 0),
    (1, 6869), (1, 124147)] (by decide +kernel)

theorem through800 (n : ℕ) (lo : 701 ≤ n) (hi : n ≤ 800) : Good n := by
  have upper : n < 801 := by omega
  rcases lt_or_ge n 721 with h | lo
  · exact block701 n lo h
  rcases lt_or_ge n 741 with h | lo
  · exact block721 n lo h
  rcases lt_or_ge n 761 with h | lo
  · exact block741 n lo h
  rcases lt_or_ge n 781 with h | lo
  · exact block761 n lo h
  exact block781 n lo upper

theorem block801 : ∀ n, 801 ≤ n → n < 821 → Good n :=
  sound 801 [
    (3, 0), (1, 2029), (1, 15259), (3, 213091), (3, 134443), (3, 33863),
    (3, 0), (1, 809), (1, 2269), (1, 811), (3, 57097), (3, 0),
    (3, 1103), (1, 1091), (3, 0), (3, 2851), (3, 14669), (3, 26777),
    (3, 1609), (1, 821)] (by decide +kernel)

theorem block821 : ∀ n, 821 ≤ n → n < 841 → Good n :=
  sound 821 [
    (3, 0), (1, 823), (3, 0), (1, 6793), (1, 1531), (1, 827),
    (3, 0), (1, 829), (1, 1213), (3, 3623), (3, 1193), (1, 2017),
    (1, 1667), (3, 5209), (3, 4019), (1, 14737), (3, 0), (1, 839),
    (1, 15581), (1, 21013)] (by decide +kernel)

theorem block841 : ∀ n, 841 ≤ n → n < 861 → Good n :=
  sound 841 [
    (1, 3109), (1, 6967), (3, 0), (1, 3659), (3, 1733), (3, 0),
    (3, 547727), (3, 1433), (3, 0), (3, 0), (3, 0), (1, 853),
    (3, 0), (3, 860267), (3, 13337), (1, 857), (3, 139361), (1, 859),
    (1, 3463), (3, 0)] (by decide +kernel)

theorem block861 : ∀ n, 861 ≤ n → n < 881 → Good n :=
  sound 861 [
    (1, 1723), (1, 863), (3, 0), (1, 15973), (1, 7349), (3, 0),
    (1, 435949), (1, 3119), (3, 0), (3, 6113), (1, 4073), (3, 0),
    (1, 1747), (3, 1117), (3, 9733), (1, 877), (3, 1171), (3, 4391),
    (1, 1867), (1, 881)] (by decide +kernel)

theorem block881 : ∀ n, 881 ≤ n → n < 901 → Good n :=
  sound 881 [
    (3, 426787), (1, 883), (3, 9803), (1, 1153), (1, 29611), (1, 887),
    (3, 95327), (1, 1423), (3, 977), (3, 6863), (1, 1783), (1, 934547),
    (3, 47017), (3, 11923), (1, 7541), (3, 115741), (3, 2029), (3, 4283),
    (3, 1033), (3, 353047)] (by decide +kernel)

theorem block901 : ∀ n, 901 ≤ n → n < 921 → Good n :=
  sound 901 [
    (1, 12983), (3, 0), (3, 0), (1, 1319), (1, 2207), (1, 907),
    (1, 68059), (3, 7607), (1, 2903), (1, 911), (1, 1823), (3, 1759),
    (1, 4019), (3, 179057), (3, 2003), (3, 488311), (1, 64921), (1, 919),
    (1, 3593), (3, 0)] (by decide +kernel)

theorem block921 : ∀ n, 921 ≤ n → n < 941 → Good n :=
  sound 921 [
    (3, 0), (1, 361909), (3, 9811), (1, 2861), (3, 1867), (3, 0),
    (1, 362069), (1, 929), (3, 40351), (3, 5051), (3, 0), (1, 4363),
    (1, 1867), (3, 5849), (1, 1871), (1, 937), (3, 4493), (3, 3089),
    (3, 2179), (1, 941)] (by decide +kernel)

theorem block941 : ∀ n, 941 ≤ n → n < 961 → Good n :=
  sound 941 [
    (3, 1283), (3, 1061), (1, 7873), (3, 1297), (1, 4591), (1, 947),
    (1, 1201), (3, 0), (3, 3823), (1, 44131), (3, 13877), (1, 953),
    (1, 1907), (3, 0), (3, 3907), (3, 0), (3, 0), (3, 2521),
    (1, 19421), (1, 6211)] (by decide +kernel)

theorem block961 : ∀ n, 961 ≤ n → n < 981 → Good n :=
  sound 961 [
    (1, 1390177), (3, 260387), (3, 45779), (3, 1723), (1, 1931), (1, 967),
    (3, 0), (1, 163673), (3, 6607), (1, 971), (1, 1021), (1, 5791),
    (3, 0), (3, 19853), (1, 1951), (1, 977), (3, 0), (3, 2999),
    (3, 0), (3, 70141)] (by decide +kernel)

theorem block981 : ∀ n, 981 ≤ n → n < 1001 → Good n :=
  sound 981 [
    (1, 4159), (1, 983), (3, 144889), (3, 8059), (1, 506183), (3, 1123),
    (3, 1637), (3, 667859), (3, 0), (1, 991), (3, 1163), (3, 11131),
    (1, 15497), (3, 9613), (3, 3541), (1, 997), (3, 4391), (3, 70117),
    (1, 9811), (3, 2633)] (by decide +kernel)

theorem from801 (n : ℕ) (lo : 801 ≤ n) (hi : n ≤ 1000) : Good n := by
  have upper : n < 1001 := by omega
  rcases lt_or_ge n 821 with h | lo
  · exact block801 n lo h
  rcases lt_or_ge n 841 with h | lo
  · exact block821 n lo h
  rcases lt_or_ge n 861 with h | lo
  · exact block841 n lo h
  rcases lt_or_ge n 881 with h | lo
  · exact block861 n lo h
  rcases lt_or_ge n 901 with h | lo
  · exact block881 n lo h
  rcases lt_or_ge n 921 with h | lo
  · exact block901 n lo h
  rcases lt_or_ge n 941 with h | lo
  · exact block921 n lo h
  rcases lt_or_ge n 961 with h | lo
  · exact block941 n lo h
  rcases lt_or_ge n 981 with h | lo
  · exact block961 n lo h
  exact block981 n lo upper

end ChenRange701To1000

theorem OMA.solution : OMA.R_oeis_a109132_R1_H2_R2_H2_R1.H1 := by
  intro n lo hi _ hChen
  have hp := (OMA.R_oeis_a109132_R1_H2_R2.chen_iff n (by omega)).mp hChen
  by_cases h : n ≤ 800
  · exact ChenRange701To1000.through800 n (by omega) h hp
  · exact ChenRange701To1000.from801 n (by omega) hi hp
