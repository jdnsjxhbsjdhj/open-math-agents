import OMAReductions.R_oeis_a109132_R1_H2_R1_H3_R1

-- Step oeis-a109132.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a109132.R1.H2.R1.H3.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 500 < n → n ≤ 800 → ¬ (n + 1).Prime → IsFactorialChenPrime (n.factorial + 1) → n ≤ 77

/-!
For each n with 501 ≤ n ≤ 800, a checked proper divisor or base-two Fermat
witness proves that at least one of n! + 1 and n!/3 + 1 is composite.
-/
namespace ChenRange501To800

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

-- Certificates for 501–700 from @mjkang-estrella.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b5186e90515135016dfe1bfb94d59ac832deae6b/proofs/oeis-a109132.R1.H2.R2.H1.lean#L214-L271

theorem block501 : ∀ n, 501 ≤ n → n < 510 → Good n :=
  sound 501 [
    (1, 983), (1, 503), (3, 32789), (1, 21925663), (1, 6173),
    (1, 691), (3, 377521), (1, 509), (1, 1019)] (by decide +kernel)

theorem block510 : ∀ n, 510 ≤ n → n < 546 → Good n :=
  sound 510 [
    (3, 3319), (1, 3449), (1, 186019), (3, 1483), (1, 787), (1, 3373),
    (1, 0), (3, 59809), (3, 83443), (1, 49999), (1, 521), (1, 8237),
    (1, 523), (1, 161137), (1, 38167), (1, 1051), (1, 4027), (1, 3581),
    (1, 3769), (1, 64014073), (3, 3539), (1, 8011), (1, 132718051), (1, 2053),
    (1, 182929), (1, 2087), (1, 1699), (1, 76919), (3, 1217), (1, 1511),
    (1, 541), (1, 1105813), (1, 5791), (1, 1087), (3, 2304479), (1, 1091)] (by decide +kernel)

theorem block546 : ∀ n, 546 ≤ n → n < 582 → Good n :=
  sound 546 [
    (1, 547), (1, 19687), (1, 809), (3, 15887), (1, 3541), (3, 736273),
    (1, 0), (1, 683), (1, 6151), (1, 8699), (1, 557), (1, 11783729),
    (3, 8726323), (1, 287887), (1, 11801), (1, 1123), (1, 563), (1, 7443979),
    (3, 255473), (1, 115045727), (3, 661), (3, 677791), (1, 569), (1, 194933),
    (1, 571), (1, 1847), (1, 0), (1, 49363), (3, 1249), (1, 1151),
    (1, 577), (1, 15359), (3, 719), (1, 1187), (3, 4019), (3, 1627867)] (by decide +kernel)

theorem block582 : ∀ n, 582 ≤ n → n < 618 → Good n :=
  sound 582 [
    (1, 7523), (3, 2861), (3, 220687), (1, 12661877), (1, 587), (3, 54547),
    (3, 1279), (1, 23975437), (3, 1574197), (1, 9625579), (1, 593), (1, 1187),
    (1, 14007823), (1, 11485219), (1, 7043), (1, 2053), (1, 599), (1, 1871),
    (1, 601), (3, 5197), (1, 471073), (1, 11447), (1, 8419), (3, 1429),
    (1, 607), (1, 1187), (1, 2659), (1, 3286957), (3, 28297), (3, 3739),
    (1, 613), (1, 0), (1, 0), (1, 2357), (1, 617), (1, 1747)] (by decide +kernel)

theorem block618 : ∀ n, 618 ≤ n → n < 654 → Good n :=
  sound 618 [
    (1, 619), (1, 8263), (1, 45737), (1, 1933), (1, 857), (1, 0),
    (3, 118213), (1, 5381), (1, 11113), (1, 1663), (1, 14392243), (1, 6299),
    (1, 631), (3, 3329), (1, 7095967), (3, 12347), (1, 102259), (1, 70507),
    (1, 41887), (1, 2281), (1, 5471), (1, 42571), (1, 641), (1, 109367),
    (1, 643), (1, 661), (1, 919), (1, 1291), (1, 647), (1, 0),
    (1, 1425583), (3, 176333), (1, 46549), (3, 2251), (1, 653), (1, 1993)] (by decide +kernel)

theorem block654 : ∀ n, 654 ≤ n → n < 690 → Good n :=
  sound 654 [
    (1, 16561), (3, 27109), (1, 11617), (1, 5179), (1, 659), (1, 1319),
    (1, 661), (1, 2267), (1, 3253), (1, 148053019), (1, 41881181), (1, 116969),
    (1, 809), (1, 0), (1, 797), (1, 2221), (1, 0), (3, 5297),
    (1, 673), (1, 908741), (1, 996407), (1, 6007), (1, 677), (1, 180838193),
    (1, 2777), (1, 3701), (1, 19993), (1, 733), (1, 683), (1, 1367),
    (3, 39733), (1, 1042087), (3, 65647), (1, 1019), (1, 1451743), (3, 77543)] (by decide +kernel)

theorem block690 : ∀ n, 690 ≤ n → n < 701 → Good n :=
  sound 690 [
    (1, 691), (1, 881), (3, 82153), (3, 1667), (1, 0), (1, 2014591),
    (1, 0), (1, 0), (1, 1243939), (1, 0), (1, 701)] (by decide +kernel)

-- Certificates for 701–800 from PR #374340.
-- Source: https://github.com/huurou/open-math-agents/blob/e984c87fe15767878823d86948f74d8d18c3e658/proofs/oeis-a109132.R1.H2.R2.H2.R1.H1.lean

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

theorem exclude (n : ℕ) (lo : 501 ≤ n) (hi : n ≤ 800) : Good n := by
  have upper : n < 801 := Nat.lt_succ_of_le hi
  rcases lt_or_ge n 510 with h | lo
  · exact block501 n lo h
  rcases lt_or_ge n 546 with h | lo
  · exact block510 n lo h
  rcases lt_or_ge n 582 with h | lo
  · exact block546 n lo h
  rcases lt_or_ge n 618 with h | lo
  · exact block582 n lo h
  rcases lt_or_ge n 654 with h | lo
  · exact block618 n lo h
  rcases lt_or_ge n 690 with h | lo
  · exact block654 n lo h
  rcases lt_or_ge n 701 with h | lo
  · exact block690 n lo h
  rcases lt_or_ge n 721 with h | lo
  · exact block701 n lo h
  rcases lt_or_ge n 741 with h | lo
  · exact block721 n lo h
  rcases lt_or_ge n 761 with h | lo
  · exact block741 n lo h
  rcases lt_or_ge n 781 with h | lo
  · exact block761 n lo h
  exact block781 n lo upper

end ChenRange501To800

theorem OMA.solution : OMA.R_oeis_a109132_R1_H2_R1_H3_R1.H1 := by
  intro n hlo hhi _ hchen
  exact False.elim (ChenRange501To800.exclude n (by omega) hhi
    ((OMA.R_oeis_a109132_R1_H2_R1.chen_iff n (by omega)).mp hchen))
