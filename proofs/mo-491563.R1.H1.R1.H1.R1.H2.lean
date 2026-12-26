import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H2

open OMA.S_mo_491563
open scoped BigOperators

private theorem binom_id (n i : ℕ) :
    ((n : ℤ) + 2) * ((n + 2).choose (i + 1) : ℤ) +
        4 * ((i : ℤ) + 2) * ((n + 1).choose (i + 2) : ℤ) =
      (2 * (n : ℤ) + 3) * ((n + 1).choose (i + 1) : ℤ) +
        3 * ((n : ℤ) + 1) * (n.choose (i + 1) : ℤ) +
          ((i : ℤ) + 1) * ((n + 1).choose i : ℤ) := by
  by_cases hi : i ≤ n + 1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    have h1n : (n + 2).choose (i + 1) = (n + 1).choose i + (n + 1).choose (i + 1) :=
      Nat.choose_succ_succ (n + 1) i
    have h2n : (n + 1).choose (i + 1) = n.choose i + n.choose (i + 1) :=
      Nat.choose_succ_succ n i
    have h3n : (n + 1) * n.choose (i + 1) = (n + 1).choose (i + 2) * (i + 2) :=
      Nat.add_one_mul_choose_eq n (i + 1)
    have h4n : n.choose i * (n + 1) = (n + 1).choose i * d := by
      have h := Nat.choose_mul_succ_eq n i
      rw [show n + 1 - i = d by omega] at h
      exact h
    have h1 : ((n + 2).choose (i + 1) : ℤ) =
        ((n + 1).choose i : ℤ) + ((n + 1).choose (i + 1) : ℤ) := by exact_mod_cast h1n
    have h2 : ((n + 1).choose (i + 1) : ℤ) = (n.choose i : ℤ) + (n.choose (i + 1) : ℤ) := by
      exact_mod_cast h2n
    have h3 : ((n : ℤ) + 1) * (n.choose (i + 1) : ℤ) =
        ((n + 1).choose (i + 2) : ℤ) * ((i : ℤ) + 2) := by exact_mod_cast h3n
    have h4 : (n.choose i : ℤ) * ((n : ℤ) + 1) = ((n + 1).choose i : ℤ) * (d : ℤ) := by
      exact_mod_cast h4n
    have h5 : (n : ℤ) + 1 = (i : ℤ) + (d : ℤ) := by exact_mod_cast hd
    linear_combination ((n : ℤ) + 2) * h1 - 4 * h3 - ((n : ℤ) + 1) * h2 +
      ((n + 1).choose i : ℤ) * h5 - h4
  · have hlt : n + 1 < i := by omega
    rw [Nat.choose_eq_zero_of_lt (show n + 2 < i + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < i + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < i + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n < i + 1 by omega),
      Nat.choose_eq_zero_of_lt hlt]
    simp

private def F (n k : ℕ) : ℤ := (n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ)

private def G (n k : ℕ) : ℤ :=
  4 * (2 * (k : ℤ) + 1) * ((n + 1).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ)

private theorem term_id (n k : ℕ) :
    ((n : ℤ) + 2) * F (n + 2) (k + 1) + G n (k + 1) =
      (2 * (n : ℤ) + 3) * F (n + 1) (k + 1) + 3 * ((n : ℤ) + 1) * F n (k + 1) + G n k := by
  have hb : ((n : ℤ) + 2) * ((n + 2).choose (2 * (k + 1)) : ℤ) +
        4 * (2 * (k : ℤ) + 3) * ((n + 1).choose (2 * (k + 1) + 1) : ℤ) =
      (2 * (n : ℤ) + 3) * ((n + 1).choose (2 * (k + 1)) : ℤ) +
        3 * ((n : ℤ) + 1) * (n.choose (2 * (k + 1)) : ℤ) +
          (2 * (k : ℤ) + 2) * ((n + 1).choose (2 * k + 1) : ℤ) := by
    have h := binom_id n (2 * k + 1)
    have e1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    have e2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    rw [e1, e2] at h
    push_cast at h
    linear_combination h
  have hc : ((k : ℤ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℤ) =
      2 * (2 * (k : ℤ) + 1) * ((2 * k).choose k : ℤ) := by
    have h := Nat.succ_mul_centralBinom_succ k
    simp only [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  simp only [F, G]
  push_cast
  linear_combination ((2 * (k + 1)).choose (k + 1) : ℤ) * hb +
    2 * ((n + 1).choose (2 * k + 1) : ℤ) * hc

private theorem telescope (n N : ℕ) :
    ((n : ℤ) + 2) * ∑ k ∈ Finset.range (N + 1), F (n + 2) k + G n N =
      (2 * (n : ℤ) + 3) * ∑ k ∈ Finset.range (N + 1), F (n + 1) k +
        3 * ((n : ℤ) + 1) * ∑ k ∈ Finset.range (N + 1), F n k := by
  induction N with
  | zero =>
    have h0 : ∀ a : ℕ, F a 0 = 1 := fun a => by simp [F]
    have hG : G n 0 = 4 * ((n : ℤ) + 1) := by simp [G]
    simp only [zero_add, Finset.sum_range_one]
    rw [h0, h0, h0, hG]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1),
      Finset.sum_range_succ _ (N + 1)]
    have ht := term_id n N
    linear_combination ih + ht

private theorem sum_F (n N : ℕ) (h : n / 2 + 1 ≤ N) :
    ∑ k ∈ Finset.range N, F n k = (centralTrinomial n : ℤ) := by
  unfold centralTrinomial
  simp only [F]
  push_cast
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    have hlt : n < 2 * x := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

theorem recurrence (n : ℕ) :
    (n + 2) * centralTrinomial (n + 2) =
      (2 * n + 3) * centralTrinomial (n + 1) + 3 * (n + 1) * centralTrinomial n := by
  have h := telescope n (n / 2 + 1)
  rw [sum_F (n + 2) (n / 2 + 1 + 1) (by omega), sum_F (n + 1) (n / 2 + 1 + 1) (by omega),
    sum_F n (n / 2 + 1 + 1) (by omega)] at h
  have hlt : n + 1 < 2 * (n / 2 + 1) + 1 := by omega
  have hG : G n (n / 2 + 1) = 0 := by
    unfold G
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [hG, add_zero] at h
  exact_mod_cast h

def fastTAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, _ => a
  | fuel + 1, k, a, b =>
      fastTAux fuel (k + 1) b (((2 * k + 3) * b + 3 * (k + 1) * a) / (k + 2))

def fastT (n : ℕ) : ℕ := fastTAux n 0 1 1

private lemma fastTAux_eq (fuel k : ℕ) :
    fastTAux fuel k (centralTrinomial k) (centralTrinomial (k + 1)) =
      centralTrinomial (k + fuel) := by
  induction fuel generalizing k with
  | zero => simp [fastTAux]
  | succ fuel ih =>
    have hrec := recurrence k
    have hdiv : ((2 * k + 3) * centralTrinomial (k + 1) + 3 * (k + 1) * centralTrinomial k) /
        (k + 2) = centralTrinomial (k + 2) := by
      rw [← hrec, mul_comm, Nat.mul_div_cancel _ (by omega)]
    simp only [fastTAux, hdiv]
    rw [ih (k + 1)]
    congr 1
    omega

lemma fastT_eq (n : ℕ) : fastT n = centralTrinomial n := by
  have h := fastTAux_eq n 0
  rw [OMA.R_mo_491563_R1_H1_R1.a_0, OMA.R_mo_491563_R1_H1_R1.a_1, zero_add] at h
  exact h

def tSmall (d : ℕ) : ℕ :=
  if d < 42 then
    if d < 21 then
      if d < 10 then
        if d < 5 then
          if d < 2 then
            if d < 1 then
              1
            else
              1
          else
            if d < 3 then
              3
            else
              if d < 4 then
                7
              else
                19
        else
          if d < 7 then
            if d < 6 then
              51
            else
              141
          else
            if d < 8 then
              393
            else
              if d < 9 then
                1107
              else
                3139
      else
        if d < 15 then
          if d < 12 then
            if d < 11 then
              8953
            else
              25653
          else
            if d < 13 then
              73789
            else
              if d < 14 then
                212941
              else
                616227
        else
          if d < 18 then
            if d < 16 then
              1787607
            else
              if d < 17 then
                5196627
              else
                15134931
          else
            if d < 19 then
              44152809
            else
              if d < 20 then
                128996853
              else
                377379369
    else
      if d < 31 then
        if d < 26 then
          if d < 23 then
            if d < 22 then
              1105350729
            else
              3241135527
          else
            if d < 24 then
              9513228123
            else
              if d < 25 then
                27948336381
              else
                82176836301
        else
          if d < 28 then
            if d < 27 then
              241813226151
            else
              712070156203
          else
            if d < 29 then
              2098240353907
            else
              if d < 30 then
                6186675630819
              else
                18252025766941
      else
        if d < 36 then
          if d < 33 then
            if d < 32 then
              53876592856681
            else
              159114492071763
          else
            if d < 34 then
              470139239360787
            else
              if d < 35 then
                1389754816243449
              else
                4109922421017093
        else
          if d < 39 then
            if d < 37 then
              12159131877715993
            else
              if d < 38 then
                35986168879543609
              else
                106542797484006471
          else
            if d < 40 then
              315544068167601787
            else
              if d < 41 then
                934837217271732457
              else
                2770417140954208377
  else
    if d < 63 then
      if d < 52 then
        if d < 47 then
          if d < 44 then
            if d < 43 then
              8212609533895771131
            else
              24352194654450483759
          else
            if d < 45 then
              72228808291130603703
            else
              if d < 46 then
                214285636273290835239
              else
                635888739568958641449
        else
          if d < 49 then
            if d < 48 then
              1887427033736750828037
            else
              5603455843421135356413
          else
            if d < 50 then
              16639279789182494873661
            else
              if d < 51 then
                49419934162239477797703
              else
                146809908211050225267003
      else
        if d < 57 then
          if d < 54 then
            if d < 53 then
              436205201395400255875959
            else
              1296299845800770981294871
          else
            if d < 55 then
              3852976120787983994126457
            else
              if d < 56 then
                11454090403374820987810053
              else
                34056162405439687297817523
        else
          if d < 60 then
            if d < 58 then
              101274272624239554221148579
            else
              if d < 59 then
                301209398674443711437222121
              else
                895986831890298248688726117
          else
            if d < 61 then
              2665608276005367141972445389
            else
              if d < 62 then
                7931413625195132933485845789
              else
                23602745006580379641930911907
    else
      if d < 73 then
        if d < 68 then
          if d < 65 then
            if d < 64 then
              70247397779505431442376687383
            else
              209099036316263774148543463251
          else
            if d < 66 then
              622481170130201072339975857491
            else
              if d < 67 then
                1853323414677693582356103222201
              else
                5518556505043478489204133557253
        else
          if d < 70 then
            if d < 69 then
              16434163743104205972001982027817
            else
              48945883475857185941477025847689
          else
            if d < 71 then
              145790709970953135458138812465527
            else
              if d < 72 then
                434297544166681706300109126558507
              else
                1293860694995118081298599613236441
      else
        if d < 78 then
          if d < 75 then
            if d < 74 then
              3855042059099936580124938565149609
            else
              11487117228265155906523774113186123
          else
            if d < 76 then
              34231997388422588678130382724372607
            else
              if d < 77 then
                102021486605414091702178117984830807
              else
                304080296820632548688921809257611271
        else
          if d < 81 then
            if d < 79 then
              906402684782675643974179816531098249
            else
              if d < 80 then
                2702025455277317626546252336223588133
              else
                8055493546032345378034184224717759977
          else
            if d < 82 then
              24017537903429183163390175566336055657
            else
              if d < 83 then
                71613946462741668079206163218526740811
              else
                213549584224047642063409640004525083439

private lemma tSmall_all : (List.range 84).all (fun d => tSmall d == fastT d) = true := by
  decide +kernel

lemma tSmall_eq (d : ℕ) (hd : d < 84) : tSmall d = centralTrinomial d := by
  have hall := List.all_eq_true.mp tSmall_all d (List.mem_range.mpr hd)
  rw [beq_iff_eq] at hall
  rw [hall, fastT_eq]

def digitProdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, p, n =>
      if n = 0 then 1
      else ((tSmall (n % p) % p) * digitProdFuel fuel p (n / p)) % p

lemma digitProdFuel_eq (fuel p n : ℕ) (hp2 : 2 ≤ p) (hp83 : p ≤ 83) (hn : n < p ^ fuel) :
    digitProdFuel fuel p n = ((Nat.digits p n).map centralTrinomial).prod % p := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    simp [digitProdFuel]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  | succ fuel ih =>
    simp only [digitProdFuel]
    by_cases hn0 : n = 0
    · subst hn0
      simp
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [if_neg hn0]
      have hlt_p : n % p < p := Nat.mod_lt n (by omega)
      have hts : tSmall (n % p) = centralTrinomial (n % p) := tSmall_eq (n % p) (by omega)
      have hdiv_lt : n / p < p ^ fuel := by
        have hmul : p * (n / p) ≤ n := Nat.mul_div_le n p
        have hpow : p ^ (fuel + 1) = p * p ^ fuel := by rw [pow_succ, mul_comm]
        rw [hpow] at hn
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul hn)
      rw [hts, ih (n / p) hdiv_lt, ← Nat.mul_mod,
        Nat.digits_eq_cons_digits_div (by omega) hn0, List.map_cons, List.prod_cons]

private lemma not_sq_of_euler {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hodd : p % 2 = 1)
    (heul : (a ^ (p / 2)) % p = p - 1) :
    ∀ x : ZMod p, x ^ 2 ≠ (a : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2div : 2 * (p / 2) = p - 1 := by omega
  intro x hx
  have hcast : ((a ^ (p / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (by rw [heul, Nat.mod_eq_of_lt (by omega)])
  have hpow : ((a ^ (p / 2) : ℕ) : ZMod p) = x ^ (p - 1) := by
    push_cast
    rw [← hx, ← pow_mul, h2div]
  rw [hpow] at hcast
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow (by omega)] at hcast
    have h0 : (0 : ℕ) % p = (p - 1) % p :=
      (ZMod.natCast_eq_natCast_iff' 0 (p - 1) p).mp (by simpa using hcast)
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · rw [ZMod.pow_card_sub_one_eq_one hx0] at hcast
    have h1 : (1 : ℕ) % p = (p - 1) % p :=
      (ZMod.natCast_eq_natCast_iff' 1 (p - 1) p).mp (by simpa using hcast)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega

def witnessPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 83]

private lemma witnessPrimes_spec :
    ∀ p ∈ witnessPrimes, p.Prime ∧ 5 ≤ p ∧ p ≤ 83 ∧ p % 2 = 1 := by
  decide +kernel

def failsAtPrime (n p : ℕ) : Bool :=
  decide (p ≤ n) && ((digitProdFuel 7 p n) ^ (p / 2) % p == p - 1)

def hasWitness (n : ℕ) : Bool :=
  witnessPrimes.any (failsAtPrime n)

private lemma hasWitness_sound {n : ℕ} (hn : n ≤ 20000) (hw : hasWitness n = true) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p) := by
  obtain ⟨p, hp_mem, hp_fail⟩ := List.any_eq_true.mp hw
  obtain ⟨hp_prime, hp5, hp83, hp_odd⟩ := witnessPrimes_spec p hp_mem
  simp only [failsAtPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_fail
  obtain ⟨hpn, heul⟩ := hp_fail
  have hn_pow : n < p ^ 7 := by
    have h57 : (5 : ℕ) ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp5 7
    omega
  have hdp := digitProdFuel_eq 7 p n (by omega) hp83 hn_pow
  have hcast : ((digitProdFuel 7 p n : ℕ) : ZMod p) =
      ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p) := by
    rw [hdp]
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (Nat.mod_mod _ _)
  refine ⟨p, hp_prime, hpn, ?_⟩
  rw [← hcast]
  exact not_sq_of_euler hp_prime hp5 hp_odd heul

def checkChunk : ℕ → ℕ → Bool
  | _, 0 => true
  | start, cnt + 1 => hasWitness start && checkChunk (start + 1) cnt

private lemma checkChunk_sound (start cnt : ℕ) (hok : checkChunk start cnt = true)
    {n : ℕ} (hlo : start ≤ n) (hhi : n < start + cnt) (h20 : n ≤ 20000) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      ∀ x : ZMod p, x ^ 2 ≠ ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p) := by
  induction cnt generalizing start with
  | zero => omega
  | succ cnt ih =>
    simp only [checkChunk, Bool.and_eq_true] at hok
    by_cases heq : n = start
    · subst heq
      exact hasWitness_sound h20 hok.1
    · exact ih (start + 1) hok.2 (by omega) (by omega)

private theorem chunk_00 : checkChunk 14 500 = true := by decide +kernel
private theorem chunk_01 : checkChunk 514 500 = true := by decide +kernel
private theorem chunk_02 : checkChunk 1014 500 = true := by decide +kernel
private theorem chunk_03 : checkChunk 1514 500 = true := by decide +kernel
private theorem chunk_04 : checkChunk 2014 500 = true := by decide +kernel
private theorem chunk_05 : checkChunk 2514 500 = true := by decide +kernel
private theorem chunk_06 : checkChunk 3014 500 = true := by decide +kernel
private theorem chunk_07 : checkChunk 3514 500 = true := by decide +kernel
private theorem chunk_08 : checkChunk 4014 500 = true := by decide +kernel
private theorem chunk_09 : checkChunk 4514 500 = true := by decide +kernel
private theorem chunk_10 : checkChunk 5014 500 = true := by decide +kernel
private theorem chunk_11 : checkChunk 5514 500 = true := by decide +kernel
private theorem chunk_12 : checkChunk 6014 500 = true := by decide +kernel
private theorem chunk_13 : checkChunk 6514 500 = true := by decide +kernel
private theorem chunk_14 : checkChunk 7014 500 = true := by decide +kernel
private theorem chunk_15 : checkChunk 7514 500 = true := by decide +kernel
private theorem chunk_16 : checkChunk 8014 500 = true := by decide +kernel
private theorem chunk_17 : checkChunk 8514 500 = true := by decide +kernel
private theorem chunk_18 : checkChunk 9014 500 = true := by decide +kernel
private theorem chunk_19 : checkChunk 9514 500 = true := by decide +kernel
private theorem chunk_20 : checkChunk 10014 500 = true := by decide +kernel
private theorem chunk_21 : checkChunk 10514 500 = true := by decide +kernel
private theorem chunk_22 : checkChunk 11014 500 = true := by decide +kernel
private theorem chunk_23 : checkChunk 11514 500 = true := by decide +kernel
private theorem chunk_24 : checkChunk 12014 500 = true := by decide +kernel
private theorem chunk_25 : checkChunk 12514 500 = true := by decide +kernel
private theorem chunk_26 : checkChunk 13014 500 = true := by decide +kernel
private theorem chunk_27 : checkChunk 13514 500 = true := by decide +kernel
private theorem chunk_28 : checkChunk 14014 500 = true := by decide +kernel
private theorem chunk_29 : checkChunk 14514 500 = true := by decide +kernel
private theorem chunk_30 : checkChunk 15014 500 = true := by decide +kernel
private theorem chunk_31 : checkChunk 15514 500 = true := by decide +kernel
private theorem chunk_32 : checkChunk 16014 500 = true := by decide +kernel
private theorem chunk_33 : checkChunk 16514 500 = true := by decide +kernel
private theorem chunk_34 : checkChunk 17014 500 = true := by decide +kernel
private theorem chunk_35 : checkChunk 17514 500 = true := by decide +kernel
private theorem chunk_36 : checkChunk 18014 500 = true := by decide +kernel
private theorem chunk_37 : checkChunk 18514 500 = true := by decide +kernel
private theorem chunk_38 : checkChunk 19014 500 = true := by decide +kernel
private theorem chunk_39 : checkChunk 19514 487 = true := by decide +kernel

theorem small_lucas_obstruction : OMA.R_mo_491563_R1_H1_R1_H1_R1.H2 := by
  intro n hlo hhi
  by_cases h_00 : n < 514
  · exact checkChunk_sound 14 500 chunk_00 (by omega) h_00 hhi
  by_cases h_01 : n < 1014
  · exact checkChunk_sound 514 500 chunk_01 (by omega) h_01 hhi
  by_cases h_02 : n < 1514
  · exact checkChunk_sound 1014 500 chunk_02 (by omega) h_02 hhi
  by_cases h_03 : n < 2014
  · exact checkChunk_sound 1514 500 chunk_03 (by omega) h_03 hhi
  by_cases h_04 : n < 2514
  · exact checkChunk_sound 2014 500 chunk_04 (by omega) h_04 hhi
  by_cases h_05 : n < 3014
  · exact checkChunk_sound 2514 500 chunk_05 (by omega) h_05 hhi
  by_cases h_06 : n < 3514
  · exact checkChunk_sound 3014 500 chunk_06 (by omega) h_06 hhi
  by_cases h_07 : n < 4014
  · exact checkChunk_sound 3514 500 chunk_07 (by omega) h_07 hhi
  by_cases h_08 : n < 4514
  · exact checkChunk_sound 4014 500 chunk_08 (by omega) h_08 hhi
  by_cases h_09 : n < 5014
  · exact checkChunk_sound 4514 500 chunk_09 (by omega) h_09 hhi
  by_cases h_10 : n < 5514
  · exact checkChunk_sound 5014 500 chunk_10 (by omega) h_10 hhi
  by_cases h_11 : n < 6014
  · exact checkChunk_sound 5514 500 chunk_11 (by omega) h_11 hhi
  by_cases h_12 : n < 6514
  · exact checkChunk_sound 6014 500 chunk_12 (by omega) h_12 hhi
  by_cases h_13 : n < 7014
  · exact checkChunk_sound 6514 500 chunk_13 (by omega) h_13 hhi
  by_cases h_14 : n < 7514
  · exact checkChunk_sound 7014 500 chunk_14 (by omega) h_14 hhi
  by_cases h_15 : n < 8014
  · exact checkChunk_sound 7514 500 chunk_15 (by omega) h_15 hhi
  by_cases h_16 : n < 8514
  · exact checkChunk_sound 8014 500 chunk_16 (by omega) h_16 hhi
  by_cases h_17 : n < 9014
  · exact checkChunk_sound 8514 500 chunk_17 (by omega) h_17 hhi
  by_cases h_18 : n < 9514
  · exact checkChunk_sound 9014 500 chunk_18 (by omega) h_18 hhi
  by_cases h_19 : n < 10014
  · exact checkChunk_sound 9514 500 chunk_19 (by omega) h_19 hhi
  by_cases h_20 : n < 10514
  · exact checkChunk_sound 10014 500 chunk_20 (by omega) h_20 hhi
  by_cases h_21 : n < 11014
  · exact checkChunk_sound 10514 500 chunk_21 (by omega) h_21 hhi
  by_cases h_22 : n < 11514
  · exact checkChunk_sound 11014 500 chunk_22 (by omega) h_22 hhi
  by_cases h_23 : n < 12014
  · exact checkChunk_sound 11514 500 chunk_23 (by omega) h_23 hhi
  by_cases h_24 : n < 12514
  · exact checkChunk_sound 12014 500 chunk_24 (by omega) h_24 hhi
  by_cases h_25 : n < 13014
  · exact checkChunk_sound 12514 500 chunk_25 (by omega) h_25 hhi
  by_cases h_26 : n < 13514
  · exact checkChunk_sound 13014 500 chunk_26 (by omega) h_26 hhi
  by_cases h_27 : n < 14014
  · exact checkChunk_sound 13514 500 chunk_27 (by omega) h_27 hhi
  by_cases h_28 : n < 14514
  · exact checkChunk_sound 14014 500 chunk_28 (by omega) h_28 hhi
  by_cases h_29 : n < 15014
  · exact checkChunk_sound 14514 500 chunk_29 (by omega) h_29 hhi
  by_cases h_30 : n < 15514
  · exact checkChunk_sound 15014 500 chunk_30 (by omega) h_30 hhi
  by_cases h_31 : n < 16014
  · exact checkChunk_sound 15514 500 chunk_31 (by omega) h_31 hhi
  by_cases h_32 : n < 16514
  · exact checkChunk_sound 16014 500 chunk_32 (by omega) h_32 hhi
  by_cases h_33 : n < 17014
  · exact checkChunk_sound 16514 500 chunk_33 (by omega) h_33 hhi
  by_cases h_34 : n < 17514
  · exact checkChunk_sound 17014 500 chunk_34 (by omega) h_34 hhi
  by_cases h_35 : n < 18014
  · exact checkChunk_sound 17514 500 chunk_35 (by omega) h_35 hhi
  by_cases h_36 : n < 18514
  · exact checkChunk_sound 18014 500 chunk_36 (by omega) h_36 hhi
  by_cases h_37 : n < 19014
  · exact checkChunk_sound 18514 500 chunk_37 (by omega) h_37 hhi
  by_cases h_38 : n < 19514
  · exact checkChunk_sound 19014 500 chunk_38 (by omega) h_38 hhi
  by_cases h_39 : n < 20001
  · exact checkChunk_sound 19514 487 chunk_39 (by omega) h_39 hhi
  omega

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1.H2 :=
  OMA.P_mo_491563_R1_H1_R1_H1_R1_H2.small_lucas_obstruction
