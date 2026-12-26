-- Credit: @zhibuzhibu
import OMAReductions.R_oeis_a230443_R1

-- Credit: @zhibuzhibu

namespace OMA.A230443H1

open OMA.S_oeis_a230443

def fastPrimeAux (k : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
      if d + 1 < 2 then fastPrimeAux k d
      else if k % (d + 1) = 0 then false
      else fastPrimeAux k d

def fastPrime (k : ℕ) : Bool :=
  if k < 2 then false else fastPrimeAux k (Nat.sqrt k)

theorem fastPrimeAux_sound {k m : ℕ} (h : fastPrimeAux k m = true) :
    ∀ d, 2 ≤ d → d ≤ m → k % d ≠ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro d hd hdm
    unfold fastPrimeAux at h
    split at h
    · exact ih h d hd (by omega)
    split at h
    · cases h
    rcases (show d = m + 1 ∨ d ≤ m by omega) with rfl | e
    · assumption
    exact ih h d hd e

theorem fastPrime_prime {k : ℕ} (h : fastPrime k = true) : Nat.Prime k := by
  unfold fastPrime at h
  split at h
  · cases h
  exact Nat.prime_def_le_sqrt.2 ⟨by omega, fun d a b c => fastPrimeAux_sound h d a b (Nat.mod_eq_zero_of_dvd c)⟩

def digits2Aux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, k =>
      if k = 0 then []
      else k % 2 :: digits2Aux fuel (k / 2)

theorem digits2Aux_eq (fuel k : ℕ) (h : k < 2 ^ fuel) :
    digits2Aux fuel k = Nat.digits 2 k := by
  induction fuel generalizing k with
  | zero => simp_all [digits2Aux]
  | succ fuel ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [digits2Aux]
    rw [digits2Aux, if_neg hk, Nat.digits_eq_cons_digits_div (by decide) hk, ih _ (by rw [pow_succ] at h; omega)]

def fastBitRuns (k : ℕ) : ℕ :=
  let ds := digits2Aux 14 k
  1 + (((ds.zip ds.tail).map
    (fun p => decide (p.1 ≠ p.2))).count true)

def goodCandidate (n p : ℕ) : Bool :=
  fastPrime p && (fastPrime (2 * n - p) &&
    decide (2 * n - 2 * p < 16384 ∧
      fastBitRuns (2 * n - 2 * p) ≤ 4))

def searchWitness (n : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
      if goodCandidate n (fuel + 1) then true
      else searchWitness n fuel

def hasGoodWitness (n : ℕ) : Bool :=
  searchWitness n n

theorem searchWitness_sound {n fuel : ℕ} (h : searchWitness n fuel = true) :
    ∃ p, 1 ≤ p ∧ p ≤ fuel ∧ goodCandidate n p = true := by
  induction fuel with
  | zero => cases h
  | succ fuel ih =>
    unfold searchWitness at h
    split at h
    · exact ⟨_, by omega, le_rfl, by assumption⟩
    obtain ⟨p, a, b, c⟩ := ih h
    exact ⟨p, a, by omega, c⟩

theorem hasGoodWitness_count {n : ℕ} (h : hasGoodWitness n = true) : 0 < goldbachRunsCount n := by
  obtain ⟨p, hp1, hpn, hgood⟩ := searchWitness_sound h
  simp only [goodCandidate, Bool.and_eq_true, decide_eq_true_eq] at hgood
  unfold goldbachRunsCount
  refine Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp1, hpn⟩,
    fastPrime_prime hgood.1, fastPrime_prime hgood.2.1, by omega, ?_⟩⟩
  rw [← show fastBitRuns (2 * n - 2 * p) = bitRuns (2 * n - 2 * p) by simp only [fastBitRuns, bitRuns, digits2Aux_eq 14 _ hgood.2.2.1]]
  exact hgood.2.2.2

def checkOne (n : ℕ) : Bool :=
  if n < 2 then true
  else if 3000 < n then true
  else if n = 1402 then true
  else hasGoodWitness n

def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne lo && checkRange (lo + 1) len

theorem checkRange_sound (len lo : ℕ) (hc : checkRange lo len = true) (n : ℕ) (h1 : lo ≤ n)
    (h2 : n < lo + len) : checkOne n = true := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    simp only [checkRange, Bool.and_eq_true] at hc
    rcases (show n = lo ∨ lo + 1 ≤ n by omega) with rfl | e
    · exact hc.1
    · exact ih _ hc.2 e (by omega)

set_option maxRecDepth 1000000 in
theorem hc : ∀ i < 10, checkRange (2 + 300 * i) 300 = true := by
  decide +kernel

end OMA.A230443H1

open OMA.A230443H1

theorem OMA.solution : OMA.R_oeis_a230443_R1.H1 := by
  intro n hn hnle hne _
  have := checkRange_sound 300 _ (hc ((n - 2) / 300) (by omega)) n (by omega) (by omega)
  rw [checkOne, if_neg (show ¬ n < 2 by omega), if_neg (show ¬ 3000 < n by omega), if_neg hne] at this
  exact hasGoodWitness_count this
